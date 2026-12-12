(** * Correctness of the bytecode compiler (M1 slice): L1 -> L2 simulation

    Running the code [compile_lam] produces for a lambda term on the
    abstract machine (Machine.v) simulates its evaluation in L1 (Eval.v).
    The proof is forward, in the style of Leroy's ZINC/CompCert compiler
    proofs; the emission layer (SimEmit.v) handles the peephole optimiser.

    - Side conditions on terms ([wf_lam]): constant tags are immediate
      ([is_immed]), block tags are in [1, 245) (no nested blocks), fewer
      than 245 non-constant and 2^24 constant branches, non-empty binders,
      applications and blocks, and scoping.
    - The arity of a matched block must be the number of binders of its
      branch: on well-typed terms this follows from typing; here [eval_ok]
      is [eval] with this condition as an extra premise (deviation, see
      PLAN.md).
    - [vrel]: the value relation; [env_rel]: environments (stack variable
      [i] is [sp[sz - in_stack[i]]], free variable at table position [q] is
      environment field [2 + q]).
    - Motives: [eval] forward, ending at the continuation ([matchk]) or, for
      continuations that return ([ret_drop]), at the state after RETURN;
      [apply] from a normalised entry state (after RESTART for a partial
      closure, ACCUMULATE for an accumulator). *)

From Stdlib Require Import List ZArith Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames.
From VMC.Machine Require Import Opcodes Values Machine.
From VMC.Lambda Require Import Syntax.
From VMC.Lambda Require Eval.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimEmit SimCompile.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

Open Scope nat_scope.
Set Warnings "-spurious-ssr-injection".

Module L := VMC.Lambda.Eval.

(** ** Evaluation with matching block arities

    [eval] (Eval.v) with the extra premise [#|ids| = #|vs|] in the rule of
    a match on a block. The VM relies on it (PUSHFIELDS pushes [#|ids|]
    fields); on well-typed terms it is a consequence of typing. *)
Inductive eval_ok : L.env -> lambda -> L.value -> Prop :=
| ok_rel ρ n v :
    nth_error ρ n = Some v ->
    eval_ok ρ (Lrel n) v
| ok_lam ρ ids b :
    eval_ok ρ (Llam ids b) (L.Vclos ρ #|ids| b)
| ok_app ρ f args vf vs v :
    eval_args_ok ρ args vs ->
    eval_ok ρ f vf ->
    apply_ok vf vs v ->
    eval_ok ρ (Lapp f args) v
| ok_int ρ tag :
    eval_ok ρ (Lint tag) (L.Vint tag)
| ok_makeblock ρ tag args vs :
    eval_args_ok ρ args vs ->
    eval_ok ρ (Lmakeblock tag args) (L.Vblock tag vs)
| ok_case_int ρ ci sc brs tag b v :
    eval_ok ρ sc (L.Vint tag) ->
    nth_error (constant_branches brs) tag = Some b ->
    eval_ok ρ b v ->
    eval_ok ρ (Lcase ci sc brs) v
| ok_case_block ρ ci sc brs tag vs ids b v :
    eval_ok ρ sc (L.Vblock tag vs) ->
    nth_error (nonconstant_branches brs) (tag - 1) = Some (ids, b) ->
    #|ids| = #|vs| ->
    eval_ok (List.rev vs ++ ρ) b v ->
    eval_ok ρ (Lcase ci sc brs) v
| ok_case_accu ρ ci sc brs a args :
    eval_ok ρ sc (L.Vaccu a args) ->
    eval_ok ρ (Lcase ci sc brs) (L.Vaccu (L.Aswitch (L.Vaccu a args) ci ρ brs) [])

with eval_args_ok : L.env -> list lambda -> list L.value -> Prop :=
| ok_args_nil ρ : eval_args_ok ρ [] []
| ok_args_cons ρ l ls v vs :
    eval_ok ρ l v -> eval_args_ok ρ ls vs -> eval_args_ok ρ (l :: ls) (v :: vs)

with apply_ok : L.value -> list L.value -> L.value -> Prop :=
| ok_apply_exact ρ n b vs v :
    vs <> [] -> #|vs| = n ->
    eval_ok (List.rev vs ++ ρ) b v ->
    apply_ok (L.Vclos ρ n b) vs v
| ok_apply_partial ρ n b vs :
    vs <> [] -> #|vs| < n ->
    apply_ok (L.Vclos ρ n b) vs (L.Vclos (List.rev vs ++ ρ) (n - #|vs|) b)
| ok_apply_over ρ n b vs1 vs2 v1 v :
    vs1 <> [] -> #|vs1| = n -> vs2 <> [] ->
    eval_ok (List.rev vs1 ++ ρ) b v1 ->
    apply_ok v1 vs2 v ->
    apply_ok (L.Vclos ρ n b) (vs1 ++ vs2) v
| ok_apply_accu a args vs :
    vs <> [] ->
    apply_ok (L.Vaccu a args) vs (L.Vaccu a (args ++ vs)).

Scheme eval_ok_mut := Induction for eval_ok Sort Prop
  with eval_args_ok_mut := Induction for eval_args_ok Sort Prop
  with apply_ok_mut := Induction for apply_ok Sort Prop.

Lemma eval_ok_eval :
  (forall ρ t v, eval_ok ρ t v -> L.eval ρ t v) /\
  (forall ρ ts vs, eval_args_ok ρ ts vs -> L.eval_args ρ ts vs) /\
  (forall f vs v, apply_ok f vs v -> L.apply f vs v).
Proof.
split; [|split].
- apply: (eval_ok_mut (fun ρ t v _ => L.eval ρ t v) (fun ρ ts vs _ => L.eval_args ρ ts vs)
                      (fun f vs v _ => L.apply f vs v)); by econstructor; eauto.
- apply: (eval_args_ok_mut (fun ρ t v _ => L.eval ρ t v) (fun ρ ts vs _ => L.eval_args ρ ts vs)
                      (fun f vs v _ => L.apply f vs v)); by econstructor; eauto.
- apply: (apply_ok_mut (fun ρ t v _ => L.eval ρ t v) (fun ρ ts vs _ => L.eval_args ρ ts vs)
                      (fun f vs v _ => L.apply f vs v)); by econstructor; eauto.
Qed.


(** ** Value and environment relations *)

Definition prefix {A} (l1 l2 : list A) : Prop := exists l3, l2 = l1 ++ l3.

Section Rel.
Variables (ge : glob_env) (c : code) (gd : list value) (lpos : label -> Z) (ak : nat -> nat).

#[local] Abbreviation placed := (placed c gd lpos).

Definition Placed (seg : bytecodes) : Prop := exists q, placed q (emit_code seg).

(** The compiled code of a function of arity [n] and body [b], at label
    [lbl], with free-variable table [FVT] (indexed by position). *)
Definition fun_code (n : nat) (b : lambda) (lbl : label) (FVT : list fv_elem) : Prop :=
  exists st body st' mx,
    cs_fv st = empty_fv /\
    compile_lam ge (comp_env_fun n) b n [Kreturn n] st = (body, st') /\
    FVT = rev (fv_rev (cs_fv st')) /\
    Placed (add_grab n lbl (ensure_stack_capacity mx body)) /\
    (forall seg, In seg (cs_funs st') -> Placed seg) /\ 0 < n.

Inductive vrel : L.value -> value -> Prop :=
| vr_int t : vrel (L.Vint t) (Vint (Z.of_nat t))
| vr_block t vs ws :
    1 <= t < last_non_constant_constructor_tag -> Forall2 vrel vs ws ->
    vrel (L.Vblock t vs) (Vblock (Z.of_nat t) ws)
| vr_clos ρ n b lbl FVT fvs :
    fun_code n b lbl FVT -> wf_lam (n + #|ρ|) b ->
    (forall q j, nth_error FVT q = Some (FVrel j) ->
       exists v w, nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ vrel v w) ->
    vrel (L.Vclos ρ n b) (Vclos (Cpos (lpos lbl)) closure_info fvs)
| vr_partial ρ n b vs lbl FVT fvs ws :
    fun_code (n + #|vs|) b lbl FVT -> wf_lam (n + #|vs| + #|ρ|) b -> 0 < n -> vs <> [] ->
    (forall q j, nth_error FVT q = Some (FVrel j) ->
       exists v w, nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ vrel v w) ->
    Forall2 vrel vs ws ->
    vrel (L.Vclos (List.rev vs ++ ρ) n b)
         (Vclos (Cpos (lpos lbl - 1)) closure_info
                (Vclos (Cpos (lpos lbl)) closure_info fvs :: ws))
| vr_accu a args wa ws :
    arel a wa -> Forall2 vrel args ws -> vrel (L.Vaccu a args) (accu_of wa ws)
with arel : L.atom -> value -> Prop :=
| ar_rel n k : ak k = n -> arel (L.Arel n) (atom_id k)
| ar_switch acc ci ρ brs wacc typ sw annot saved envv r sz FV lc lb rest :
    vrel acc wacc ->
    sz <= #|saved| ->
    (forall i, i < nb_stack r -> exists pos v w,
       nth_error (in_stack r) i = Some pos /\ nth_error ρ i = Some v /\
       nth_error saved (sz - pos) = Some w /\ vrel v w) ->
    (forall q j, nth_error FV q = Some (FVrel j) -> exists v w,
       nth_error ρ (nb_stack r + j - 1) = Some v /\ field envv (2 + q) = Some w /\ vrel v w) ->
    placed sw (emit_code (Kswitch lc lb :: rest)) ->
    #|lc| = #|constant_branches brs| -> #|lb| = S #|nonconstant_branches brs| ->
    arel (L.Aswitch acc ci ρ brs)
         (Vblock atom_switch_tag
            [wacc; Vblock default_tag [Vcode (Cpos typ); Vcode (Cpos sw); annot;
                                       Vblock default_tag saved; envv]]).

(** Environments: stack variable [i] is [sp[sz - in_stack[i]]], free
    variable at table position [q] is environment field [2 + q]. *)
Definition env_rel (ρ : L.env) (r : comp_env) (sz : nat) (FV : list fv_elem) (R : regs) : Prop :=
  sz <= #|r_sp R| /\
  (forall i, i < nb_stack r -> exists pos v w,
     nth_error (in_stack r) i = Some pos /\ nth_error ρ i = Some v /\
     nth_val (r_sp R) (sz - pos) = Some w /\ vrel v w) /\
  (forall q j, nth_error FV q = Some (FVrel j) -> exists v w,
     nth_error ρ (nb_stack r + j - 1) = Some v /\ field (r_env R) (2 + q) = Some w /\ vrel v w).

(** The compilation environment: stack positions are in [1, sz - t], [t]
    temporaries being above the topmost variable. *)
Definition cenv_ok (r : comp_env) (sz t : nat) : Prop :=
  offset r = 0 /\ #|in_stack r| = nb_stack r /\
  forall i pos, nth_error (in_stack r) i = Some pos -> 1 <= pos /\ pos + t <= sz.


(** ** Returning and applying *)

(** The entry state of a function application: [w] applied to [args]
    above the stack [stk] (as APPLY, APPTERM and RETURN leave it). *)
Definition entry (w : value) (args : list value) (stk : stack) : state :=
  mkState (if w is Vclos cp _ _ then cp else Caccumulate) (map SVal args ++ stk) w w
          (#|args| - 1).

Definition is_fun (v : L.value) : Prop :=
  match v with L.Vclos _ _ _ | L.Vaccu _ _ => True | _ => False end.

Definition stack_shape (k : nat) (R : regs) (extras : list value) (ra : codeptr) (e : value)
    (x : nat) (rest : stack) : Prop :=
  exists L, r_sp R = L ++ map SVal extras ++ frame ra e x ++ rest /\ #|L| = k /\
            r_extra R = #|extras|.

(** The state right after RETURN. *)
Definition raw_ret (w : value) (extras : list value) (ra : codeptr) (e : value) (x : nat)
    (rest : stack) : state :=
  match extras with
  | [] => mkState ra rest w e x
  | _ => entry w extras (frame ra e x ++ rest)
  end.

#[local] Abbreviation matchk := (matchk c gd lpos).
#[local] Abbreviation star := (star c gd).

(** Normalisation of an entry state: the RESTART of a partial
    application, the ACCUMULATE of an accumulator. *)
Definition norm (s s' : state) : Prop :=
  match decode c (st_pc s) with
  | Some (Irestart, _) | Some (Iaccumulate, _) => step_rel c gd s (Continue s')
  | _ => s' = s
  end.

(** Where a function body ends: after its RETURN, either back in the
    caller, or applying the result to the remaining arguments. *)
Definition done_ret (w : value) (extras : list value) (ra : codeptr) (e : value) (x : nat)
    (rest : stack) (s' : state) : Prop :=
  match extras with
  | [] => s' = mkState ra rest w e x
  | _ => norm (entry w extras (frame ra e x ++ rest)) s'
  end.

(** The post-condition of evaluating a subterm whose code is followed by
    [cont]. *)
Definition Post (cont : bytecodes) (t : nat) (v : L.value) (s : state) (R : regs) : Prop :=
  match ret_drop cont with
  | Some k =>
      forall extras ra e x rest,
        (extras <> [] -> is_fun v) -> stack_shape k R extras ra e x rest ->
        exists w s', star s s' /\ vrel v w /\ done_ret w extras ra e x rest s'
  | None => exists w s', star s s' /\ vrel v w /\ matchk cont t s' (set_accu R w)
  end.

Definition P_eval (ρ : L.env) (t : lambda) (v : L.value) : Prop :=
  forall r sz cont code st st' FV tt s R,
    wf_lam #|ρ| t -> compile_lam ge r t sz cont st = (code, st') -> fv_ok st ->
    prefix (rev (fv_rev (cs_fv st'))) FV -> (forall seg, In seg (cs_funs st') -> Placed seg) ->
    cenv_ok r sz tt -> matchk code tt s R -> env_rel ρ r sz FV R ->
    Post cont tt v s R.

Definition P_args (ρ : L.env) (ls : list lambda) (vs : list L.value) : Prop :=
  forall r base i c0 code st st' FV tt s R,
    forallb (wf_lam #|ρ|) ls -> ls <> [] ->
    args_loop (compile_lam ge r) base i ls c0 st = (code, st') -> fv_ok st ->
    prefix (rev (fv_rev (cs_fv st'))) FV -> (forall seg, In seg (cs_funs st') -> Placed seg) ->
    i + #|ls| - 1 <= base ->
    cenv_ok r (base - (i + #|ls| - 1)) tt -> matchk code tt s R ->
    env_rel ρ r (base - (i + #|ls| - 1)) FV R ->
    ret_drop (if i =? 0 then c0 else Kpush :: c0) = None ->
    exists w ws s', star s s' /\ Forall2 vrel vs (w :: ws) /\
      matchk (if i =? 0 then c0 else Kpush :: c0) (tt + #|ls| - 1) s'
             (mkRegs (map SVal ws ++ r_sp R) w (r_env R) (r_extra R)).

Definition P_apply (f : L.value) (vs : list L.value) (v : L.value) : Prop :=
  forall wf ws extras ra e x rest s,
    vrel f wf -> Forall2 vrel vs ws -> (extras <> [] -> is_fun v) ->
    norm (entry wf (ws ++ extras) (frame ra e x ++ rest)) s ->
    exists w s', star s s' /\ vrel v w /\ done_ret w extras ra e x rest s'.

(** ** Returning *)

Lemma drop_app n L X : n <= #|L| -> drop n (L ++ X) = Some (skipn n L ++ X).
Proof.
move=> H; rw /drop length_app.
have -> : (n <=? #|L| + #|X|) = true by apply/Nat.leb_le; lia.
by rw skipn_app (_ : n - #|L| = 0) //; lia.
Qed.

Lemma pop_frame_frame ra e x rest : pop_frame (frame ra e x ++ rest) = Some (ra, e, x, rest).
Proof.
rw /pop_frame /=; have -> : (Z.of_nat x <? 0)%Z = false by apply/Z.ltb_ge; lia.
by rw Nat2Z.id.
Qed.

Lemma ret_step pc n p sp accu env extras ra e x rest :
  decode c pc = Some (Ireturn n, p) ->
  drop n sp = Some (map SVal extras ++ frame ra e x ++ rest) ->
  (extras <> [] -> exists cp i fs, accu = Vclos cp i fs) ->
  step_rel c gd (mkState pc sp accu env #|extras|) (Continue (raw_ret accu extras ra e x rest)).
Proof.
move=> Hd Hdr Hf; case: extras Hdr Hf => [|w ws] Hdr Hf.
- by apply: SR_return Hd Hdr (pop_frame_frame _ _ _ _).
- have [cp [i [fs ->]]] := Hf ltac:(discriminate).
  rw /raw_ret /entry /= Nat.sub_0_r.
  by apply: SR_return_apply Hd Hdr _.
Qed.

Definition clos_val (v : value) : Prop := exists cp i fs, v = Vclos cp i fs.

Lemma ret_exec cont t s R k extras ra e x rest :
  matchk cont t s R -> ret_drop cont = Some k -> stack_shape k R extras ra e x rest ->
  (extras <> [] -> clos_val (r_accu R)) ->
  star s (raw_ret (r_accu R) extras ra e x rest).
Proof.
elim: cont t s R k => [|i cont IH] t s R k //.
case: i => //=.
- (* Klabel *)
  move=> l Hm Hk Hsh Hf; have [q [_ [_ Hm']]] := matchk_label _ _ _ _ _ _ _ _ Hm.
  exact: IH Hm' Hk Hsh Hf.
- (* Kpop *)
  move=> m Hm; case Hk': (ret_drop cont) => [k'|] //= [<-] [L [Esp [HL Hx]]] Hf.
  have Hdr := drop_app m L (map SVal extras ++ frame ra e x ++ rest) ltac:(lia).
  rw -Esp in Hdr.
  have [s' [Hs Hm']] := advance _ _ _ _ _ _ _ _ _ Hm erefl
    (ltac:(by rw /= Hdr) : sexec1 (Kpop m) R = Some (set_sp R _)) (fun _ E => ltac:(discriminate E)).
  apply: star_trans Hs _.
  apply: (IH _ _ _ _ Hm' Hk') => //.
  exists (skipn m L); split => //; split => //; rw length_skipn; lia.
- (* Kreturn *)
  move=> n Hm [<-] [L [Esp [HL Hx]]] Hf.
  have [q [Es Hpl]] := matchk_ctrl _ _ _ _ _ _ _ _ Hm erefl.
  have [Hd _] := decode_instr c gd lpos (Kreturn n) _ q _ erefl erefl Hpl.
  apply: star_one; rw Es /at_pc Hx; apply: ret_step Hd _ Hf.
  by rw Esp -HL drop_app // skipn_all.
- (* Kjump *)
  move=> Hm [<-] [L [Esp [HL Hx]]] Hf.
  have [q [n [p [Hpc [Hd [Hdr [Ha [He Hx']]]]]]]] := matchk_jump _ _ _ _ _ _ _ Hm.
  apply: star_one; rw -[s]at_pc_regs_of Hpc /at_pc /= Ha He Hx' Hx.
  apply: ret_step Hd _ Hf; rw Hdr Esp.
  by case: L HL {Esp} => // _.
Qed.

Lemma norm_star s s' : norm s s' -> star s s'.
Proof.
rw /norm; case: (decode c (st_pc s)) => [[i p]|]; last by move=> ->; apply: star_refl.
case: i => *; first [by subst; apply: star_refl | by apply: star_one].
Qed.

End Rel.
