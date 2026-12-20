(** * Pending arguments are on the stack: a static analysis of the bytecode

    [rocq_extra_args] counts the arguments of the current application
    beyond those its function has taken; they are on the VM stack, below
    the words of the current function. This file proves, for bytecode
    accepted by a static check ([depth_ok]), that every reachable state at
    a code position has [rocq_extra_args ≤ length sp] ([pending_run]):
    with the stack capacity (Machine/StackCheck.v, Repr/Loop.v), this
    bounds [rocq_extra_args], which the C keeps in a [long] and stores
    tagged in return frames (Refine/Progress.v, [l2_extra]). No such bound
    holds for arbitrary code: a function that pops its argument and a
    pending one ([POP 2]), pushes two words and tail-calls itself with them
    ([APPTERM 2 2]) keeps its stack and raises [rocq_extra_args] by one at
    each call.

    ** The depth table

    [D : dtable] gives for a code position [q] a depth [d]
    ([dep D q = Some d]): a state at [Cpos q] has at least
    [d + rocq_extra_args] words on its stack ([at_ok]). The depth counts
    the words of the current function above its pending arguments: its
    arguments, its locals and the words pushed since. [dep_ok] checks [D]
    locally at each position with a depth: depths are non-negative, and
    each successor of the instruction has at most the depth the
    instruction leaves ([dsuccs], [dle]), as follows.
    - Straight-line instructions: [d' ≤ d + k], [k] the number of words
      pushed (negative for pops).
    - Function entries: a closure applied by APPLY(n), APPTERM(n), RETURN
      with extra arguments, or GRAB/GRABREC/ACCUMULATE returning, is entered
      with [rocq_extra_args + 1] words: its code position has depth at most
      1 ([dentry]). They are the labels of CLOSURE and CLOSUREREC and the
      RESTART before GRAB and around GRABREC; every closure value has an
      entry or [accumulate] as code (CodeBound's [vb] for the set of
      entries).
    - Calls: APPLY [n] and RETURN [n] need [n ≤ d] (the [n] arguments, resp.
      the [n] words popped, are words of the current function), APPTERM
      [nargs slot] needs [slot ≤ d]: the pending arguments lie below. GRAB
      [n] takes [n] pending arguments ([d + n]); the GRAB with a negative
      operand [-n] of fixpoint bodies without a leading lambda gives [n]
      ([d - n]).
    - Return frames: PUSH_RETADDR and APPLY1..4 save [rocq_extra_args] in a
      frame, which returns to its label with that [rocq_extra_args] and
      the words below the frame: the label has at most the depth of the
      instruction (minus the arguments, for APPLY1..4). PUSH_RETADDR zeroes
      [rocq_extra_args] and pushes the 3 words of the frame ([d + 3]).
      Every frame of the stack is kept in the invariant ([dframes]); the
      frames returning to [accumulate] are not constrained, since nothing
      needs the bound there (ACCUMULATE pops its arguments and a frame).

    - Cofixpoints: CLOSURECOFIX is as CLOSUREREC, SETFIELD pops a word.
      MAKESWITCHBLOCK and PROJ forcing a cofixpoint enter the closure of
      its body, an entry, with its [nargs + 1] arguments on the stack and
      [rocq_extra_args = nargs], above a frame that returns to the SWITCH
      of the match ([swlbl], a successor of MAKESWITCHBLOCK at its depth),
      resp. to the PROJ itself; the values of the store are checked as
      the others ([di_store]).

    [depth_table] computes a table by forward sweeps over the code: each
    position's depth is the least bound its predecessors give. The sweeps
    start from position 0, at depth 0, and from the code of the closures
    in the global data, at depth 1 ([entries]). The value of a constant
    may be such a closure, into the code of the linked body of the
    constant, which no code reached from position 0 leads to. [depth_ok]
    checks the table: the soundness theorem only uses the check
    ([dtable_ok]).

    ** A dynamic condition

    As in StackCheck.v, PUSHACCMANY must copy values ([pam_ok]): a copied
    return address would be a frame at a new height. Compiled code meets
    it (Machine/Dyn.v). *)
From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import ZArith List Lia.
From VMC.Machine Require Import Opcodes Values Machine StackCheck CodeBound.
Import ListNotations.

Open Scope Z_scope.

(** ** The depth table *)

Definition dtable : Type := list (option Z).

Definition dep (D : dtable) (p : Z) : option Z :=
  if p <? 0 then None else nth (Z.to_nat p) D None.

(** A function entry: depth at most 1. *)
Definition dentry (D : dtable) (q : Z) : bool :=
  if dep D q is Some d then d <=? 1 else false.

(** The constraint [(q, b)]: position [q] has a depth of at most [b]. *)
Definition dle (D : dtable) (qb : Z * Z) : bool :=
  if dep D qb.1 is Some d then d <=? qb.2 else false.

(** The constraints of instruction [i], of depth [d], whose operands end
    at [p']. *)
Definition dsuccs (c : code) (i : instr) (p' d : Z) : list (Z * Z) :=
  match i with
  | Iacc _ | Ienvacc _ | Igetfield _ | Iconst _ | Igetglobal _
  | Iproj _ | Iensurestackcapacity _ | Ioffsetclosure _ | Irestart => [(p', d)]
  | Imakeswitchblock _ swlbl _ _ => [(p', d); (swlbl, d)]
  | Isetfield _ => [(p', d - 1)]
  | Ipush | Ipushacc _ | Ipushenvacc _ | Ipushconst _ | Ipushgetglobal _ | Ipushoffsetclosure _ =>
      [(p', d + 1)]
  | Ipushaccmany _ n | Ipushenvaccmany _ n | Ipushfields n => [(p', d + Z.of_nat n)]
  | Ipop n => [(p', d - Z.of_nat n)]
  | Imakeblock n _ => [(p', d - Z.of_nat (n - 1))]
  | Iclosure n lbl => [(p', d - Z.of_nat (n - 1)); (lbl, 1)]
  | Iclosurerec n _ _ lbls | Iclosurecofix n _ _ lbls =>
      (p', d - Z.of_nat (n - 1)) :: map (fun l => (l, 1)) lbls
  | Ipush_retaddr ra => [(p', d + 3); (ra, d)]
  | Iapply_short n => [(p', d - Z.of_nat n)]
  | Igrab n => [(p', d + Z.of_nat n); (p' - 3, 1)]
  | Igrabneg n => [(p', d - Z.of_nat n)]
  | Iswitch nc nb =>
      if (0 <=? nc) && (0 <=? nb) && (nc + nb <=? Z.of_nat (length c)) then
        flat_map (fun j => if fetch c (p' + Z.of_nat j) is Some ofs then [(p' + ofs, d)] else [])
          (seq 0 (Z.to_nat (nc + nb)))
      else []
  | Ibranch lbl => [(lbl, d)]
  | Igrabrec n => (p' + 1, d) :: (p', 1) :: (if n is O then [] else [(p' - 3, 1)])
  | Iapply _ | Iappterm _ _ | Ireturn _ | Iaccumulate | Imakeaccu _ | Istop => []
  end.

(** The conditions of instruction [i] on its own depth [d]. *)
Definition dside (c : code) (i : instr) (d : Z) : bool :=
  match i with
  | Iapply n | Ireturn n => Z.of_nat n <=? d
  | Iappterm _ slot => Z.of_nat slot <=? d
  | Iswitch nc nb => (0 <=? nc) && (0 <=? nb) && (nc + nb <=? Z.of_nat (length c))
  | _ => true
  end.

Definition dep_ok (c : code) (D : dtable) (p : Z) : bool :=
  match dep D p with
  | None => true
  | Some d =>
      (0 <=? d) &&
      match decode c (Cpos p) with
      | None => true
      | Some (i, p') => dside c i d && forallb (dle D) (dsuccs c i p' d)
      end
  end.

Definition dtable_ok (c : code) (D : dtable) : bool :=
  forallb (fun k => dep_ok c D (Z.of_nat k)) (seq 0 (length D)).

(** ** Computing the table: forward sweeps *)

(** The code positions of the closures in a value: those that [vb]
    checks. *)
Definition cp_entries (cp : codeptr) : list Z :=
  match cp with Cpos q => [q] | Caccumulate => [] end.

Fixpoint entries (v : value) : list Z :=
  match v with
  | Vblock _ fs => flat_map entries fs
  | Vclos cp _ fs => cp_entries cp ++ flat_map entries fs
  | Vinfix cps fs _ => flat_map cp_entries cps ++ flat_map entries fs
  | _ => []
  end.

(** The constraints that start the sweeps: the initial position, and the
    entries of the closures of the global data [gd]. *)
Definition dstart (gd : list value) : list (Z * Z) :=
  (0, 0) :: map (fun q => (q, 1)) (flat_map entries gd).

(** One pass over the positions [k .. k + n - 1]: [pend] holds the
    constraints on these positions, those that start the sweep ([dstart])
    and those given by this pass on later positions, [back] those on
    earlier (or the same) positions given by the previous pass (the
    backward jumps of the nested switch on more than 245 constructors);
    the pass returns the table and its own backward constraints. *)
Fixpoint fsweep (c : code) (back : list (Z * Z)) (k n : nat) (pend : list (Z * Z))
    (acc : dtable) (nback : list (Z * Z)) : dtable * list (Z * Z) :=
  match n with
  | O => (rev acc, nback)
  | S n =>
      let p := Z.of_nat k in
      let cs := filter (fun qb => qb.1 =? p) (pend ++ back) in
      let pend := filter (fun qb => negb (qb.1 =? p)) pend in
      let o := fold_left (fun o qb => Some (if o is Some a then Z.min a qb.2 else qb.2)) cs None in
      match o with
      | None => fsweep c back (S k) n pend (None :: acc) nback
      | Some d =>
          let new := if decode c (Cpos p) is Some (i, p') then dsuccs c i p' d else [] in
          fsweep c back (S k) n (filter (fun qb => p <? qb.1) new ++ pend) (Some d :: acc)
            (filter (fun qb => qb.1 <=? p) new ++ nback)
      end
  end.

Fixpoint fsweeps (c : code) (start : list (Z * Z)) (fuel : nat) (back : list (Z * Z)) : dtable :=
  let '(D, nback) := fsweep c back 0 (length c) start [] [] in
  match fuel with
  | O => D
  | S fuel => if forallb (dle D) nback then D else fsweeps c start fuel nback
  end.

Definition depth_table (c : code) (gd : list value) : dtable := fsweeps c (dstart gd) 8 [].

(** The static check: the table, closure values of the global data with
    entry code, and position 0 at depth at most 0 (the interpreter starts
    there with the pending arguments, if any, on the stack). *)
Definition depth_ok (c : code) (gd : list value) : bool :=
  let D := depth_table c gd in
  dtable_ok c D && forallb (vb (dentry D)) gd &&
  (if dep D 0 is Some d then d <=? 0 else false).

(** ** The invariant *)

Section inv.
Context (D : dtable).

(** Control at [cp] with [h] words on the stack and [rocq_extra_args]
    equal to [x]. *)
Definition at_ok (cp : codeptr) (x h : nat) : Prop :=
  match cp with
  | Cpos q => exists d, dep D q = Some d /\ d + Z.of_nat x <= Z.of_nat h
  | Caccumulate => True
  end.
Arguments at_ok : simpl never.

(** Every return frame of the stack, when popped. *)
Fixpoint dframes (sp : stack) : Prop :=
  match sp with
  | [] => True
  | SVal _ :: sp => dframes sp
  | SRetAddr ra :: sp => at_ok ra (saved_extra sp) (length sp - 2) /\ dframes sp
  end.

Definition ditem (it : stack_item) : bool :=
  match it with SVal v => vb (dentry D) v | SRetAddr _ => true end.

Record dinv (s : state) : Prop := {
  di_pc : at_ok (st_pc s) (st_extra s) (length (st_sp s));
  di_frames : dframes (st_sp s);
  di_accu : vb (dentry D) (st_accu s);
  di_env : vb (dentry D) (st_env s);
  di_stack : forallb ditem (st_sp s);
  di_store : forallb (cb (dentry D)) (st_store s);
}.

(** ** Lemmas *)

Lemma dtable_ok_dep c q d : dtable_ok c D -> dep D q = Some d -> dep_ok c D q.
Proof.
rw /dtable_ok /dep => /forallb_forall H. case: Z.ltb_spec => // Hq Hn.
have Hl : (Z.to_nat q < length D)%nat.
{ case: (Nat.lt_ge_cases (Z.to_nat q) (length D)) => // Hge. by rw nth_overflow in Hn. }
have := H (Z.to_nat q). rw Z2Nat.id //. apply. apply/in_seq. lia.
Qed.

Lemma dle_at q b x h : dle D (q, b) -> b + Z.of_nat x <= Z.of_nat h -> at_ok (Cpos q) x h.
Proof. rw /dle /at_ok /=. case E: dep => [d|] // /Z.leb_le Hd Hb. exists d. split=> //. lia. Qed.

(** Entering a closure: its [rocq_extra_args + 1] arguments are on the
    stack. *)
Lemma entry_at v cp x h : vb (dentry D) v -> code_val v = Some cp -> (x + 1 <= h)%nat -> at_ok cp x h.
Proof.
move=> Hv /(code_val_vb _ _ _ Hv). case: cp => [e|] //=. rw /dentry /at_ok.
case E: dep => [d|] // /Z.leb_le Hd Hh. exists d. split=> //. lia.
Qed.

Lemma dframes_vals vs sp : dframes (map SVal vs ++ sp) <-> dframes sp.
Proof. by elim: vs. Qed.

Lemma dframes_skipn n sp : dframes sp -> dframes (skipn n sp).
Proof. elim: n sp => [|n IH] [|[v|ra] sp] //= H; apply: IH => //. by case: H. Qed.

Lemma ditems_vals vs sp : forallb ditem (map SVal vs ++ sp) = forallb (vb (dentry D)) vs && forallb ditem sp.
Proof. elim: vs => //= v vs ->. by rw andbA. Qed.

Lemma ditems_skipn n sp : forallb ditem sp -> forallb ditem (skipn n sp).
Proof. elim: n sp => [|n IH] [|it sp] //= /andP [_ H]. exact: IH. Qed.

Lemma nth_val_d sp n v : forallb ditem sp -> nth_val sp n = Some v -> vb (dentry D) v.
Proof.
rw /nth_val => /forallb_forall H. case E: nth_error => [[w|]|] // [<-].
exact: (H _ (nth_error_In _ _ E)).
Qed.

Lemma firstn_ditems n l : forallb ditem l -> forallb (vb (dentry D)) (map item_value (firstn n l)).
Proof.
elim: l n => [|it l IH] [|n] //= /andP [Hi Hl]. rw (IH n Hl) andbT. by case: it Hi.
Qed.

Lemma saved_stack_d a sp sz v : forallb ditem sp -> saved_stack a sp sz = Some v -> vb (dentry D) v.
Proof.
move=> Hs. case: sz => [|sz] /=; first by case=> <-.
case: is_tailrec_switch => [b|] //. case E: slice => [ws|] // [<-] /=.
move: E. rw /slice. case: Nat.eqb => // -[<-].
apply: (firstn_ditems (S sz)). exact: ditems_skipn.
Qed.

(** Popping a frame. *)
Lemma pop_frame_d sp ra e x sp' :
  pop_frame sp = Some (ra, e, x, sp') -> dframes sp -> forallb ditem sp ->
  at_ok ra x (length sp') /\ dframes sp' /\ vb (dentry D) e /\ forallb ditem sp'.
Proof.
move=> /pop_frame_inv -> /= [H1 H2] /andP [He Hs].
move: H1. rw Nat2Z.id. have -> : (length sp' - 0 = length sp')%nat by lia. done.
Qed.

Lemma vals_of_d (nw : stack) :
  Forall (fun it => exists v, it = SVal v /\ vb (dentry D) v) nw ->
  exists vs, nw = map SVal vs /\ forallb (vb (dentry D)) vs.
Proof.
elim: nw => [|it nw IH]; first by exists [].
move=> /Forall_cons_iff [[v [-> Hv]] /IH [vs [-> Hvs]]]. exists (v :: vs). by rw /= Hv.
Qed.
End inv.
Arguments at_ok : simpl never.

(** ** One step *)

Section step.
Context (c : code) (gd : list value) (D : dtable).
Hypothesis Htab : dtable_ok c D.
Hypothesis Hgd : forallb (vb (dentry D)) gd.

Local Ltac zify_len := rw ?length_app ?length_map ?length_skipn ?length_cons /=.

Lemma gd_d n v : nth_error gd n = Some v -> vb (dentry D) v.
Proof. move=> E. exact: (proj1 (forallb_forall _ _) Hgd _ (nth_error_In _ _ E)). Qed.

(** The values of the store. *)
Lemma accu_args_d σ v args :
  forallb (cb (dentry D)) σ -> vb (dentry D) v -> accu_args σ v = Some args ->
  forallb (vb (dentry D)) args.
Proof.
move=> Hσ. case: v => //= [cp info [|a fs] //= /andP [_ /andP [_ H]] [<-] //|l _].
case E: nth_error => [cl|] //= [<-].
by have /andP [] := proj1 (forallb_forall _ _) Hσ _ (nth_error_In _ _ E).
Qed.

Lemma closure_words_d σ v cp info fs :
  forallb (cb (dentry D)) σ -> vb (dentry D) v -> closure_words σ v = Some (cp, info, fs) ->
  cp_ok (dentry D) cp /\ forallb (vb (dentry D)) fs.
Proof.
move=> Hσ. case: v => //= [cp' info' fs' /andP [H1 H2] [<- _ <-] //|l _].
case E: nth_error => [cl|] // [<- _ <-] /=. split=> //.
exact: (proj1 (forallb_forall _ _) Hσ _ (nth_error_In _ _ E)).
Qed.

(** The instructions that pop [rocq_extra_args + 1] arguments and a
    frame. *)
Lemma dinv_ret args sp1 sp ra e x accu' σ :
  dframes D (map SVal args ++ sp1) -> forallb (ditem D) (map SVal args ++ sp1) ->
  pop_frame sp1 = Some (ra, e, x, sp) ->
  (forallb (vb (dentry D)) args -> vb (dentry D) accu') ->
  forallb (cb (dentry D)) σ ->
  dinv D (mkState ra sp accu' e x σ).
Proof.
rw dframes_vals ditems_vals => Hfr /andP [Hargs Hs] E Ha Hσ.
case: (pop_frame_d _ _ _ _ _ _ E Hfr Hs) => Hra [Hfr2 [Hve Hs2]].
constructor=> //=. exact: Ha.
Qed.

Lemma dinv_accumulate p p0 sp accu env extra σ s' :
  dinv D (mkState p sp accu env extra σ) ->
  exec c gd Iaccumulate p0 (mkState p sp accu env extra σ) = Some (Continue s') -> dinv D s'.
Proof.
case=> /= _ Hfr Ha He Hs Hst.
case E0: closure_words => [[[cp info] fs]|] //.
case E1: pop_vals => [[args sp1]|] //. case E2: pop_frame => [[[[ra e] x] sp2]|] //.
case E3: alloc_accu => [v σ'] [<-].
case: (pop_vals_inv _ _ _ _ E1) => Esp _. subst sp.
move: Hfr Hs. rw dframes_vals ditems_vals => Hfr /andP [Hargs Hs].
case: (pop_frame_d _ _ _ _ _ _ E2 Hfr Hs) => Hra [Hfr2 [Hve Hs2]].
have [Hcp Hfs] := closure_words_d _ _ _ _ _ Hst He E0.
have Hall : forallb (vb (dentry D)) (fs ++ args) by rw forallb_app Hfs Hargs.
move: E3. rw /alloc_accu. case: (fs ++ args) Hall => [|a l] /=.
- move=> _ [<- <-]. constructor=> //=. by rw Hcp.
- move=> /andP [Ha' Hl]. case: is_cofix_atom => -[<- <-]; constructor=> //=.
  + by rw forallb_app Hst /= /cb /= Ha' Hl.
  + by rw Hcp Ha' Hl.
Qed.

(** MAKESWITCHBLOCK and PROJ forcing a cofixpoint. *)
Lemma dinv_force q ra sp accu env extra σ atom f cp args :
  dinv D (mkState (Cpos q) sp accu env extra σ) ->
  at_ok D (Cpos ra) extra (length sp) ->
  sfield σ accu 2 = Some atom -> field atom 0 = Some f -> code_val f = Some cp ->
  accu_args σ accu = Some args ->
  dinv D (mkState cp (SVal accu :: map SVal args ++ frame (Cpos ra) env extra ++ sp)
            accu f (length args) σ).
Proof.
case=> /= _ Hfr Ha He Hs Hst Hra E1 Ef Ec Eargs.
have Hf : vb (dentry D) f by exact: field_vb (sfield_vb _ _ _ _ _ Hst Ha E1) Ef.
have Hargs := accu_args_d _ _ _ Hst Ha Eargs.
constructor=> //=.
- apply: entry_at Hf Ec _. zify_len. lia.
- by rw dframes_vals /= Nat2Z.id Nat.sub_0_r.
- by rw Ha ditems_vals Hargs /= He Hs.
Qed.

Lemma dinv_closurecofix q p d sp accu env extra σ nvars start typlbls lbls s' :
  dep D q = Some d -> d + Z.of_nat extra <= Z.of_nat (length sp) ->
  forallb (dle D) ((p, d - Z.of_nat (nvars - 1)) :: map (fun l => (l, 1)) lbls) ->
  dinv D (mkState (Cpos q) sp accu env extra σ) ->
  exec c gd (Iclosurecofix nvars start typlbls lbls) p (mkState (Cpos q) sp accu env extra σ)
    = Some (Continue s') ->
  dinv D s'.
Proof.
move=> Hdq Hc /= /andP [Hok Hlbl] [/= _ Hfr Ha He Hs Hst]. case: ifP => // _.
case E: pop_vals => [[fvs sp2]|] // [<-].
have [Esp Hl] := pop_vals_inv _ _ _ _ E.
have Hs1 : forallb (ditem D) (if nvars is O then sp else SVal accu :: sp) by case: (nvars) => //=; rw Ha Hs.
have Hfr1 : dframes D (if nvars is O then sp else SVal accu :: sp) by case: (nvars).
have Hl1 : length (if nvars is O then sp else SVal accu :: sp) = (length sp + (if nvars is O then 0 else 1))%nat
  by case: (nvars) => /=; lia.
move: Hs1 Hfr1 Hl1. rw Esp dframes_vals ditems_vals => /andP [Hfvs Hs2] Hfr2 Hl1.
constructor=> //=.
+ apply: dle_at Hok _. move: Hl1. zify_len. case: (nvars) Hl => [|k] Hl /=; lia.
+ rw forallb_app Hst /=.
  set cenv := _ ++ _.
  have : forallb (vb (dentry D)) cenv.
  { rw /cenv !forallb_app Hfvs /= !andbT. by elim: (seq _ _). }
  move: cenv => cenv Hcenv.
  elim: (lbls) Hlbl => //= l ls IH /andP [H1 /IH ->]. move: H1. rw /cb /dle /dentry /=.
  case: dep => [d3|] // ->. by rw Hcenv.
Qed.

Lemma dinv_setfield q p d sp accu env extra σ n s' :
  dep D q = Some d -> d + Z.of_nat extra <= Z.of_nat (length sp) ->
  dle D (p, d - 1) ->
  dinv D (mkState (Cpos q) sp accu env extra σ) ->
  exec c gd (Isetfield n) p (mkState (Cpos q) sp accu env extra σ) = Some (Continue s') ->
  dinv D s'.
Proof.
move=> Hdq Hc Hok [/= _ Hfr Ha He Hs Hst].
case: accu Ha => // l _. case: n => [|[|[|n]]] //. case: sp Hc Hfr Hs => [|[a|ra] sp] //= Hc Hfr /andP [Hva Hs].
case E: set_atom => [σ'|] // [<-].
constructor=> //=; first by apply: dle_at Hok _; lia.
move: E. rw /set_atom. case E: nth_error => [cl|] // [<-].
have /andP [_ Hcl] := proj1 (forallb_forall _ _) Hst _ (nth_error_In _ _ E).
move: Hst. rw -{1}(firstn_skipn l σ) !forallb_app => /andP [-> Hsk] /=.
rw /cb /= Hva Hcl /=. move: Hsk. rw -{1}(firstn_skipn 1 (skipn l σ)) forallb_app skipn_skipn => /andP [_].
by rw Nat.add_1_l.
Qed.

Lemma dinv_step s i p s' :
  pam_ok c s -> dinv D s ->
  decode c (st_pc s) = Some (i, p) -> exec c gd i p s = Some (Continue s') -> dinv D s'.
Proof.
case: s => pc sp accu env extra σ Hpam Hinv Hd Hex.
case: (Hinv) => /= Hpc Hfr Ha He Hs Hst.
case: pc Hpam Hinv Hd Hex Hpc => [q|] Hpam Hinv Hd Hex Hpc; last first.
{ case: Hd => Ei Ep; subst i p. exact: dinv_accumulate Hinv Hex. }
case: Hpc => d [Hdq Hc]. cbn [st_pc] in Hd. have := dtable_ok_dep _ _ _ _ Htab Hdq. rw /dep_ok Hdq Hd => /andP [/Z.leb_le Hd0 /andP [Hside Hok]].
have {}Hpam : forall first size p', decode c (Cpos q) = Some (Ipushaccmany first size, p') ->
    Forall (fun it => exists v, it = SVal v) (skipn (first + 1 - size) (firstn first sp)) := Hpam.
clear Hinv.
have Hsw : forall nc nb, exec c gd (Iswitch nc nb) p (mkState (Cpos q) sp accu env extra σ) = Some (Continue s') ->
    0 <= nc -> 0 <= nb ->
    exists idx ofs, 0 <= idx < nc + nb /\ fetch c (p + idx) = Some ofs /\
      s' = mkState (Cpos (p + ofs)) sp accu env extra σ.
{ move=> nc nb Hx Hnc Hnb. exact: exec_switch Hnc Hnb Hx. }
case: i Hd Hex Hside Hok => /=.
(* Iacc *)
- move=> n Hd. case E: nth_val => [v|] // [<-] _ /andP [Hok _].
  constructor=> //=; [(apply: dle_at Hok _; lia) | exact: nth_val_d Hs E].
(* Ipush *)
- move=> Hd [<-] _ /andP [Hok _]. constructor=> //=; [|by rw Ha Hs].
  apply: dle_at Hok _. lia.
(* Ipushacc *)
- move=> n Hd. case E: nth_val => [v|] // [<-] _ /andP [Hok _].
  have Hs' : forallb (ditem D) (SVal accu :: sp) by rw /= Ha Hs.
  constructor=> //=; [|exact: nth_val_d Hs' E]. apply: dle_at Hok _. lia.
(* Ipushaccmany *)
- move=> first [|size] Hd //.
  case E1: pushaccmany_fill => [sp'|] //. case E2: nth_val => [v|] // [<-] _ /andP [Hok _].
  have HP : Forall (fun it => exists v, it = SVal v /\ vb (dentry D) v)
      (skipn (first + 1 - size) (firstn (S first) (SVal accu :: sp))).
  { have Hok' : forall l, Forall (fun it => exists v, it = SVal v) l -> forallb (ditem D) l ->
        Forall (fun it => exists v, it = SVal v /\ vb (dentry D) v) l.
    { elim=> //= it l IH /Forall_cons_iff [[v' Ev] /IH H] /andP [Hi Hl].
      constructor; last exact: H Hl. exists v'. by subst it. }
    have Hsf : forall m, forallb (ditem D) (skipn m (firstn first sp)).
    { move=> m. move: Hs. rw -{1}(firstn_skipn first sp) forallb_app => /andP [Hs1 _].
      move: Hs1. rw -{1}(firstn_skipn m (firstn first sp)) forallb_app. by case/andP. }
    have := Hpam _ _ _ Hd. rw firstn_cons.
    case E: (first + 1 - size)%nat => [|m] /=.
    - have -> : (first + 1 - S size = 0)%nat by lia. rw skipn_O => H.
      constructor; first by exists accu. apply: Hok' H _. by have := Hsf 0%nat; rw skipn_O.
    - have -> : (first + 1 - S size = m)%nat by lia. move=> H. exact: Hok' H (Hsf m). }
  rw (_ : (S size - 1 = size)%nat) in E1; first lia.
  case: (fill_inv_win _ _ _ _ _ E1 HP) => nw [Esp' [Hl /vals_of_d [vs [Enw Hvs]]]]. subst sp' nw.
  have Hs' : forallb (ditem D) (map SVal vs ++ SVal accu :: sp) by rw ditems_vals Hvs /= Ha Hs.
  constructor=> //=; [|by rw dframes_vals|exact: nth_val_d Hs' E2].
  apply: dle_at Hok _. zify_len. rw length_map in Hl. lia.
(* Ipop *)
- move=> n Hd. case E: drop => [sp1|] // [<-] _ /andP [Hok _].
  case: (drop_inv _ _ _ E) => -> Hn.
  constructor=> //=; [|exact: dframes_skipn|exact: ditems_skipn].
  apply: dle_at Hok _. rw length_skipn. lia.
(* Ienvacc *)
- move=> n Hd. case E: field => [v|] // [<-] _ /andP [Hok _].
  constructor=> //=; [(apply: dle_at Hok _; lia) | exact: field_vb He E].
(* Ipushenvacc *)
- move=> n Hd. case E: field => [v|] // [<-] _ /andP [Hok _].
  constructor=> //=; [|exact: field_vb He E|by rw Ha Hs]. apply: dle_at Hok _. lia.
(* Ipushenvaccmany *)
- move=> first [|size] Hd //.
  case E1: field => [v|] //. case E2: fields_from => [vs|] // [<-] _ /andP [Hok _].
  have Hl := fields_from_length _ _ _ _ E2.
  constructor=> //=; [|by rw dframes_vals|exact: field_vb He E1|].
  + apply: dle_at Hok _. zify_len. lia.
  + by rw ditems_vals (fields_from_vb _ _ _ _ _ He E2) /= Ha Hs.
(* Ipush_retaddr *)
- move=> ra Hd [<-] _ /andP [Hok1 /andP [Hok2 _]].
  constructor=> //=; [| |by rw He Hs].
  + apply: dle_at Hok1 _. rw /frame /=. lia.
  + rw Nat2Z.id Nat.sub_0_r. split=> //. apply: dle_at Hok2 _. lia.
(* Iapply *)
- move=> [|n] Hd //. case E: code_val => [cp|] // [<-] /Z.leb_le Hn _.
  constructor=> //=. apply: entry_at Ha E _. lia.
(* Iapply_short *)
- move=> n Hd. case E1: pop_vals => [[args sp1]|] //. case E: code_val => [cp|] // [<-] _ /andP [Hok _].
  case: (pop_vals_inv _ _ _ _ E1) => Esp Hl. subst sp.
  move: Hfr Hs. rw dframes_vals ditems_vals => Hfr /andP [Hargs Hs].
  move: Hc. zify_len => Hc.
  constructor=> //=.
  + apply: entry_at Ha E _. zify_len. lia.
  + rw dframes_vals /= Nat2Z.id. have -> : (length sp1 - 0 = length sp1)%nat by lia.
    split=> //. apply: dle_at Hok _. lia.
  + by rw ditems_vals Hargs /= He Hs.
(* Iappterm *)
- move=> [|n] slot Hd //. case: (Nat.leb_spec (S n) slot) => // Hn.
  case E1: pop_vals => [[args sp1]|] //. case E2: drop => [sp2|] //. case E: code_val => [cp|] // [<-] /Z.leb_le Hslot _.
  case: (pop_vals_inv _ _ _ _ E1) => Esp Hl. subst sp. case: (drop_inv _ _ _ E2) => -> Hd2.
  move: Hfr Hs. rw dframes_vals ditems_vals => Hfr /andP [Hargs Hs]. move: Hc. zify_len => Hc.
  constructor=> //=.
  + apply: entry_at Ha E _. zify_len. lia.
  + rw dframes_vals. exact: dframes_skipn.
  + by rw ditems_vals Hargs (ditems_skipn _ _ _ Hs).
(* Ireturn *)
- move=> n Hd. clear Hsw. case E1: drop => [sp1|] //. case: (drop_inv _ _ _ E1) => Esp1 Hn. subst sp1.
  case: extra Hc => [|e] Hc.
  + case E2: pop_frame => [[[[ra e] x] sp2]|] // [<-] _ _.
    case: (pop_frame_d _ _ _ _ _ _ E2 (dframes_skipn _ _ _ Hfr) (ditems_skipn _ _ _ Hs))
      => Hra [Hfr2 [Hve Hs2]].
    by constructor.
  + case E: code_val => [cp|] // [<-] /Z.leb_le Hok _.
    constructor=> //=; [|exact: dframes_skipn|exact: ditems_skipn].
    apply: entry_at Ha E _. rw length_skipn. lia.
(* Irestart *)
- move=> Hd. clear Hsw. case: env He => //= cp info [|e args] He //= [<-] _ /andP [Hok _].
  move: He => /andP [Hcp /andP [He Hargs]].
  constructor=> //=.
  + apply: dle_at Hok _. zify_len. lia.
  + by rw dframes_vals.
  + by rw ditems_vals Hs andbT; exact Hargs.
(* Igrab *)
- move=> n Hd. case: (Nat.leb_spec n extra) => Hn.
  + case=> <- _ /andP [Hok _]. constructor=> //=. apply: dle_at Hok _. lia.
  + case E1: pop_vals => [[args sp1]|] //. case E2: pop_frame => [[[[ra e] x] sp2]|] // [<-].
    move=> _ /andP [_ /andP [Hok3 _]].
    case: (pop_vals_inv _ _ _ _ E1) => Esp _. subst sp.
    apply: (dinv_ret _ _ _ _ _ _ _ _ Hfr Hs E2 _ Hst) => /= Hargs.
    move: Hok3. rw /dle /dentry /=. case: dep => [d3|] // ->. by rw He Hargs.
(* Igrabneg *)
- move=> n Hd [<-] _ /andP [Hok _]. constructor=> //=. apply: dle_at Hok _. lia.
(* Iclosure *)
- move=> nv lbl Hd. case E: pop_vals => [[fvs sp2]|] // [<-] _ /andP [Hok /andP [Hlbl _]].
  have [Esp Hl] := pop_vals_inv _ _ _ _ E.
  have Hs1 : forallb (ditem D) (if nv is O then sp else SVal accu :: sp) by case: (nv) => //=; rw Ha Hs.
  have Hfr1 : dframes D (if nv is O then sp else SVal accu :: sp) by case: (nv).
  have Hl1 : length (if nv is O then sp else SVal accu :: sp) = (length sp + (if nv is O then 0 else 1))%nat
    by case: (nv) => /=; lia.
  move: Hs1 Hfr1 Hl1. rw Esp dframes_vals ditems_vals => /andP [Hfvs Hs2] Hfr2 Hl1.
  constructor=> //=.
  + apply: dle_at Hok _. move: Hl1. zify_len. case: (nv) Hl => [|k] Hl /=; lia.
  + move: Hlbl. rw /dle /dentry /=. case: dep => [d3|] // ->. by rw Hfvs.
(* Imakeblock *)
- move=> [|k] tag Hd; case: andb => //.
  + case=> <- _ /andP [Hok _]. constructor=> //=. (apply: dle_at Hok _; lia).
  + case E: pop_vals => [[fs sp1]|] // [<-] _ /andP [Hok _].
    case: (pop_vals_inv _ _ _ _ E) => Esp Hl. subst sp.
    move: Hfr Hs. rw dframes_vals ditems_vals => Hfr /andP [Hfs Hs].
    constructor=> //=; last by rw Ha Hfs.
    apply: dle_at Hok _. move: Hc. zify_len. lia.
(* Iswitch *)
- move=> nc nb Hd Hx /andP [/andP [/Z.leb_le Hnc /Z.leb_le Hnb] /Z.leb_le Hk].
  have -> : (0 <=? nc) && (0 <=? nb) && (nc + nb <=? Z.of_nat (length c)) = true.
  { apply/andP; split; [apply/andP; split|]; apply/Z.leb_le; lia. }
  move=> /forallb_forall Hok.
  case: (Hsw _ _ Hx Hnc Hnb) => idx [ofs [Hi [Eo Es]]]. subst s'.
  have Hin : In (p + ofs, d) (flat_map (fun j => if fetch c (p + Z.of_nat j) is Some ofs then [(p + ofs, d)] else [])
                (seq 0 (Z.to_nat (nc + nb)))).
  { apply/in_flat_map. exists (Z.to_nat idx). split; first by apply/in_seq; lia.
    have -> : Z.of_nat (Z.to_nat idx) = idx by lia. rw Eo. by left. }
  constructor=> //=. apply: dle_at (Hok _ Hin) _. lia.
(* Ipushfields *)
- move=> n Hd. case E: fields_from => [vs|] // [<-] _ /andP [Hok _].
  have Hl := fields_from_length _ _ _ _ E.
  constructor=> //=; [|by rw dframes_vals|by rw ditems_vals (fields_from_vb _ _ _ _ _ Ha E) Hs].
  apply: dle_at Hok _. zify_len. lia.
(* Igetfield *)
- move=> n Hd. case E: sfield => [v|] // [<-] _ /andP [Hok _].
  constructor=> //=; [apply: dle_at Hok _; lia | exact: (sfield_vb _ _ _ _ _ Hst Ha E)].
(* Iensurestackcapacity *)
- move=> sz Hd [<-] _ /andP [Hok _]. constructor=> //=. apply: dle_at Hok _. lia.
(* Iconst *)
- move=> n Hd [<-] _ /andP [Hok _]. constructor=> //=. apply: dle_at Hok _. lia.
(* Ipushconst *)
- move=> n Hd [<-] _ /andP [Hok _]. constructor=> //=; [|by rw Ha Hs].
  apply: dle_at Hok _. lia.
(* Igetglobal *)
- move=> n Hd. case E: nth_error => [v|] // [<-] _ /andP [Hok _].
  constructor=> //=; [apply: dle_at Hok _; lia | exact: gd_d E].
(* Ipushgetglobal *)
- move=> n Hd. case E: nth_error => [v|] // [<-] _ /andP [Hok _].
  constructor=> //=; [apply: dle_at Hok _; lia | exact: gd_d E | by rw Ha Hs].
(* Iaccumulate *)
- move=> Hd Hx _ _. clear Hsw.
  have Hinv0 : dinv D (mkState (Cpos q) sp accu env extra σ) by split=> //; exists d.
  exact: (dinv_accumulate (Cpos q) _ sp accu env extra σ _ Hinv0 Hx).
(* Imakeswitchblock *)
- move=> typlbl swlbl annot sz Hd. case E1: sfield => [atom|] //. case E2: tag_of => [t|] //.
  have Hinv0 : dinv D (mkState (Cpos q) sp accu env extra σ) by split=> //; exists d.
  case: ifP => _.
  { case Ef: field => [f|] //. case Ec: code_val => [cp|] //. case Eargs: accu_args => [args|] //.
    move=> [<-] _ /andP [_ /andP [Hsl _]].
    apply: (dinv_force _ _ _ _ _ _ _ _ _ _ _ Hinv0 _ E1 Ef Ec Eargs). apply: dle_at Hsl _. lia. }
  case: ifP => _.
  { case Ef: field => [res|] // [<-] _ /andP [_ /andP [Hsl _]].
    constructor=> //=; first by apply: dle_at Hsl _; lia.
    exact: field_vb (sfield_vb _ _ _ _ _ Hst Ha E1) Ef. }
  case E3: nth_error => [a|] //. case E4: saved_stack => [sv|] // [<-] _ /andP [Hok _].
  constructor=> //=; first by apply: dle_at Hok _; lia.
  have Ha' := gd_d _ _ E3.
  by rw Ha Ha' He (saved_stack_d _ _ _ _ _ Hs E4).
(* Ibranch *)
- move=> lbl Hd [<-] _ /andP [Hok _]. constructor=> //=. apply: dle_at Hok _. lia.
(* Imakeaccu *)
- move=> n Hd. case E1: pop_vals => [[args sp1]|] //. case E2: pop_frame => [[[[ra e] x] sp2]|] // [<-] _ _.
  case: (pop_vals_inv _ _ _ _ E1) => Esp _. subst sp.
  apply: (dinv_ret _ _ _ _ _ _ _ _ Hfr Hs E2 _ Hst) => /= ->. done.
(* Iproj *)
- move=> n Hd. have Eq := decode_proj _ _ _ _ Hd.
  have Hinv0 : dinv D (mkState (Cpos q) sp accu env extra σ) by split=> //; exists d.
  case: ifP => _.
  + case E1: sfield => [atom|] //. case E2: tag_of => [t|] //.
    case: ifP => _.
    { case Ef: field => [f|] //. case Ec: code_val => [cp|] //. case Eargs: accu_args => [args|] //.
      move=> [<-] _ _. rw Eq.
      apply: (dinv_force _ _ _ _ _ _ _ _ _ _ _ Hinv0 _ E1 Ef Ec Eargs). by exists d. }
    case: ifP => _.
    { case Ef: field => [res|] // [<-] _ _.
      constructor=> //=; first by rw Eq; exists d.
      exact: field_vb (sfield_vb _ _ _ _ _ Hst Ha E1) Ef. }
    move=> -[<-] _ /andP [Hok _].
    constructor=> //=; first by apply: dle_at Hok _; lia.
    by rw Ha.
  + case E: field => [v|] // [<-] _ /andP [Hok _].
    constructor=> //=; [apply: dle_at Hok _; lia | exact: field_vb Ha E].
(* Iclosurerec *)
- move=> nv start tl lbls Hd. case: ifP => // _.
  case E: pop_vals => [[fvs sp2]|] // [<-] _ /andP [Hok Hlbl].
  have [Esp Hl] := pop_vals_inv _ _ _ _ E.
  have Hs1 : forallb (ditem D) (if nv is O then sp else SVal accu :: sp) by case: (nv) => //=; rw Ha Hs.
  have Hfr1 : dframes D (if nv is O then sp else SVal accu :: sp) by case: (nv).
  have Hl1 : length (if nv is O then sp else SVal accu :: sp) = (length sp + (if nv is O then 0 else 1))%nat
    by case: (nv) => /=; lia.
  move: Hs1 Hfr1 Hl1. rw Esp dframes_vals ditems_vals => /andP [Hfvs Hs2] Hfr2 Hl1.
  constructor=> //=.
  + apply: dle_at Hok _. move: Hl1. zify_len. case: (nv) Hl => [|k] Hl /=; lia.
  + apply/andP; split.
    * elim: (lbls) Hlbl => //= l ls IH /andP [H1 /IH ->]. move: H1. rw /dle /dentry /=.
      case: dep => [d3|] // ->. done.
    * by rw forallb_app Hfvs.
(* Igrabrec *)
- move=> n Hd. clear Hsw. case: (Nat.leb_spec n extra) => Hn.
  + case E1: nth_val => [v|] //. have Hv := nth_val_d _ _ _ _ Hs E1. case: is_accu.
    * case E2: pop_vals => [[args sp1]|] //. case E3: pop_vals => [[w sp2]|] //.
      case E4: pop_vals => [[rest sp3]|] //. case E5: pop_frame => [[[[ra e] x] sp4]|] // [<-].
      move=> _ /andP [_ /andP [Hok2 _]].
      case: (pop_vals_inv _ _ _ _ E2) => Esp _. case: (pop_vals_inv _ _ _ _ E3) => Esp1 _.
      case: (pop_vals_inv _ _ _ _ E4) => Esp2 _. subst sp sp1 sp2.
      move: Hfr Hs. rw !dframes_vals !ditems_vals => Hfr /andP [Hargs /andP [_ /andP [Hrest Hs]]].
      case: (pop_frame_d _ _ _ _ _ _ E5 Hfr Hs) => Hra [Hfr2 [Hve Hs2]].
      have Hp : dentry D p by move: Hok2; rw /dle /dentry /=; case: dep.
      constructor=> //=. by rw Hv Hp He Hargs Hrest.
    * case E2: field => [info|] //. case: info E2 => // ofs E2. case E3: offset_closure => [env'|] // [<-].
      move=> _ /andP [Hok _].
      constructor=> //=; [apply: dle_at Hok _; lia | exact: offset_closure_vb He E3].
  + case E1: pop_vals => [[args sp1]|] //. case E2: pop_frame => [[[[ra e] x] sp2]|] // [<-].
    move=> _ /andP [_ /andP [_ Hok3]].
    case: n Hd Hn Hok3 => [|n] Hd Hn; first lia. move=> /andP [Hok3 _].
    case: (pop_vals_inv _ _ _ _ E1) => Esp _. subst sp.
    apply: (dinv_ret _ _ _ _ _ _ _ _ Hfr Hs E2 _ Hst) => /= Hargs.
    move: Hok3. rw /dle /dentry /=. case: dep => [d3|] // ->. by rw He Hargs.
(* Ioffsetclosure *)
- move=> n Hd. case E: offset_closure => [v|] // [<-] _ /andP [Hok _].
  constructor=> //=; [apply: dle_at Hok _; lia | exact: offset_closure_vb He E].
(* Ipushoffsetclosure *)
- move=> n Hd. case E: offset_closure => [v|] // [<-] _ /andP [Hok _].
  constructor=> //=; [apply: dle_at Hok _; lia | exact: offset_closure_vb He E | by rw Ha Hs].
(* Iclosurecofix *)
- move=> nv start tl lbls Hd Hx _ Hok.
  have Hinv0 : dinv D (mkState (Cpos q) sp accu env extra σ) by split=> //; exists d.
  exact: (dinv_closurecofix _ _ _ _ _ _ _ _ _ _ _ _ _ Hdq Hc Hok Hinv0 Hx).
(* Isetfield *)
- move=> n Hd Hx _ /andP [Hok _].
  have Hinv0 : dinv D (mkState (Cpos q) sp accu env extra σ) by split=> //; exists d.
  exact: (dinv_setfield _ _ _ _ _ _ _ _ _ _ Hdq Hc Hok Hinv0 Hx).
(* Istop *)
- done.
Qed.
End step.

(** ** Runs *)

Section run.
Context (c : code) (gd : list value).

Lemma dinv_star D s s' :
  dtable_ok c D -> forallb (vb (dentry D)) gd ->
  star c gd s s' -> (forall t, star c gd s t -> pam_ok c t) -> dinv D s -> dinv D s'.
Proof.
move=> Htab Hgd. elim=> {s s'} [s|s s1 s2 Hst _ IH] Hpam Hinv //.
move: (step_sound _ _ _ _ Hst). rw /step. case Hd: decode => [[i p]|] // Hex.
have Hinv1 := dinv_step c gd D Htab Hgd _ _ _ _ (Hpam _ (star_refl _ _ _)) Hinv Hd Hex.
apply: IH Hinv1 => t Ht. apply: Hpam. exact: star_step Hst Ht.
Qed.

(** The pending arguments are on the stack, along runs of code accepted
    by [depth_ok]. *)
Theorem pending_run s0 s :
  depth_ok c gd -> dinv (depth_table c gd) s0 -> (forall t, star c gd s0 t -> pam_ok c t) ->
  star c gd s0 s ->
  forall q, st_pc s = Cpos q -> (st_extra s <= length (st_sp s))%nat.
Proof.
rw /depth_ok => /andP [/andP [Htab Hgd] _] Hinv0 Hpam Hrun q Hq.
have [Hpc _ _ _ _] := dinv_star _ _ _ Htab Hgd Hrun Hpam Hinv0.
move: Hpc. rw Hq /= => -[d [Hd Hle]].
have := dtable_ok_dep _ _ _ _ Htab Hd. rw /dep_ok Hd => /andP [/Z.leb_le H0 _]. lia.
Qed.

(** A sufficient condition on the initial state: at position 0, with no
    code pointer into the program in its values ([CodeBound.nocode]: no
    closure but accumulators, no return address into the code), and its
    pending arguments, if any, on the stack. *)
Lemma dinv_init s :
  depth_ok c gd -> nocode s -> st_pc s = Cpos 0 -> (st_extra s <= length (st_sp s))%nat ->
  dinv (depth_table c gd) s.
Proof.
rw /depth_ok => /andP [_ H0]. case: s => pc sp accu env extra σ [/= Ha [He [Hs Hσ]]] /= -> Hx.
constructor=> /=; last by elim: σ Hσ => //= cl σ IH /andP [/(cb_mono (dentry (depth_table c gd))) -> /IH].
- move: H0. rw /at_ok. case E: dep => [d|] // /Z.leb_le Hd. exists d. split=> //. lia.
- elim: sp Hs {Hx} => [|[v|[q|]] sp IH] //=; first by move=> /andP [_ H]; exact: IH H.
  move=> H. split; [by rw /at_ok | exact: IH H].
- exact: vb_mono.
- exact: vb_mono.
- elim: sp Hs {Hx} => [|[v|[q|]] sp IH] //= /andP [H1 H2]. by rw (vb_mono _ _ H1) (IH H2).
Qed.
End run.
