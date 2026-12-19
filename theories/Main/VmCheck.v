(** * The hypotheses of the top theorem hold, by computation

    [Top.vm_conv_sound] assumes, for each side, that the VM ran on the term
    ([Top.vm_ran]). For a closed term and a concrete environment, this file
    proves it from computations ([vm_ran_check]): the translation of the
    term, the linker's check (Compile/Link.v) and the loader's checks
    (Refine/Load.v). Test/Ring.v applies it.

    The OCaml side is a concrete one. The foreign words are integers, one
    for each key ([fw]); a key stands for a variable, a constant of [cs],
    an inductive type of [ids], or one of the sorts [SProp] and [Prop]
    (the remainder of the key by 4 tells which), and [dec] reads it back.
    A constant, inductive type or sort that is not listed gets the key
    [junk], which [dec] reads as nothing: the theorems hold for any lists,
    but the conversion test recognises the listed names only. The payloads
    [RelKey n] of the atom table are blocks, which [dec] does not read
    either. *)

From Stdlib Require Import List ZArith Lia PeanoNat.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames.
From MetaRocq.PCUIC Require Import PCUICAst.
From VMC.Machine Require Values Machine.
From VMC.Compile Require Import Emit Bytegen SimCompile Sim SimProgram Link.
From VMC.Repr Require Model.
From VMC.Refine Require Repr Load.
From VMC.Refine Require Import ConvL3.
From VMC.Lambda Require Import Syntax Translate Optimize Denote Ctable CtableSound VmInv Conv.
From VMC.Main Require Import Slice Reentry ConvL3Read World Top VmRan Popstop.
From Stdlib Require Import ssreflect ssrfun ssrbool.

Section Keys.
Variables (cs : list kername) (ids : list inductive).

Fixpoint index {A} `{ReflectEq A} (x : A) (l : list A) : option nat :=
  match l with
  | [] => None
  | y :: l => if x == y then Some 0 else option_map S (index x l)
  end.

Lemma index_nth {A} `{ReflectEq A} (x : A) l i : index x l = Some i -> nth_error l i = Some x.
Proof.
elim: l i => [|y l IH] i //=; case: eqb_spec => [-> [<-]|_] //.
by case E: index => [j|] // [<-] /=; exact: IH.
Qed.

Definition junk := 11.
Definition key {A} `{ReflectEq A} (r : nat) (l : list A) (x : A) : nat :=
  match index x l with Some i => 4 * i + r | None => junk end.
Definition sort_key (s : sort) : nat :=
  match s with sSProp => 3 | sProp => 7 | sType _ => junk end.
Definition fw (k : nat) : Model.word := Model.WInt (Z.of_nat k).
Definition ak (k : nat) : nat := k / 4.

(** The key a word stands for, if [fw] made it. *)
Definition word_key (w : Model.word) : nat :=
  match w with Model.WInt z => if (0 <=? z)%Z then Z.to_nat z else junk | _ => junk end.

Lemma word_key_fw k : word_key (fw k) = k.
Proof. rw /word_key /fw; case: Z.leb_spec => H; lia. Qed.

Lemma fw_word_key w : word_key w <> junk -> w = fw (word_key w).
Proof. case: w => //= z; case: Z.leb_spec => // Hz _; rw /fw; congr Model.WInt; lia. Qed.

Arguments word_key : simpl never.
Arguments fw : simpl never.
Arguments Nat.div : simpl never.
Arguments Nat.modulo : simpl never.

Definition unkey {A} (r : nat) (l : list A) (k : nat) : option A :=
  if k mod 4 =? r then nth_error l (k / 4) else None.

Lemma unkey_key {A} `{ReflectEq A} r l (x y : A) : r < 3 ->
  unkey r l (key r l x) = Some y -> y = x.
Proof.
rw /unkey /key => Hr; case E: index => [i|]; last first.
  by have -> : (junk mod 4 =? r) = false by apply/Nat.eqb_neq; change (3 <> r); lia.
have -> : (4 * i + r) / 4 = i by symmetry; apply (Nat.div_unique _ 4 _ r); lia.
by rw (index_nth _ _ _ E); case: ifP => // _ [].
Qed.

Definition dec : odec := mk_odec
  (fun _ w => let k := word_key w in if k mod 4 =? 0 then Some (k / 4) else None)
  (fun _ w => let k := word_key w in
     match unkey 1 cs k with Some c => if key 1 cs c =? k then Some c else None | None => None end)
  (fun w => unkey 2 ids (word_key w))
  (fun w => match word_key w with 3 => Some sSProp | 7 => Some sProp | _ => None end).

Definition genv (Σ : global_env_ext) : glob_env :=
  mk_glob_env (fun ind => rtbl Σ (mk_case_info ind 0 Relevant)) sort_key (key 2 ids) (key 1 cs)
    (fun _ => Values.Vint 0) [].

Lemma fw_int k : exists z, fw k = Model.WInt z.
Proof. by eexists. Qed.

Lemma key_mod r l (x : kername) : r < 3 -> key r l x mod 4 = r \/ key r l x = junk.
Proof.
rw /key => Hr; case: index => [i|]; last by right.
by left; symmetry; apply (Nat.mod_unique _ 4 i r); lia.
Qed.

(** The hypotheses of the top theorem on one side ([side_ok]), from the
    checks of the linker and of the loader. *)
Lemma side_ok_dec Σ tab vals lam acc stop popstop efuel fuel envv gdp
    (ge := link_env (genv Σ) tab vals) (P := compile_program ge lam)
    (R := mk_rside lam ak acc fw gdp stop popstop)
    (Htab : ctab_of Σ = tab)
    (Hlink : link_check efuel fuel (genv Σ) tab vals 0 lam)
    (Hload : Load.load_check (pg_code P) (pg_globals P) acc envv = true)
    (Hstop : stop_at (pg_code P) stop)
    (Hpopstop : forall n p, popstop n = Some p -> popstop_at (pg_code P) n p) :
  side_ok ge dec (ccode Σ) R.
Proof.
have [Hacc [H32 _]] := Load.load_check_ok _ _ _ _ Hload.
constructor => //.
- move=> h k n /=; rw word_key_fw; case: ifP => // _ [<-] //.
- move=> h p n /=; case: Nat.eqb_spec => // Hm [<-]; exists (word_key p); split => //.
  by apply: fw_word_key => E; move: Hm; rw E.
- move=> ind i /=; rw word_key_fw; exact: unkey_key.
- by move=> s s' /=; rw word_key_fw; case: s => [| |u] //= -[].
- move=> h kn n /=; rw word_key_fw; case: Nat.eqb_spec => // H0.
  by case: (key_mod 1 cs kn ltac:(lia)) H0 => ->.
- move=> h kn c /=; rw word_key_fw; case E: unkey => [c'|] //; case: ifP => // _ [<-].
  by apply: unkey_key E; lia.
- move=> h k c /=; rw word_key_fw; case E: unkey => [c'|] //; case: Nat.eqb_spec => // <- [<-] //.
- exact: (link_check_ccode _ _ _ _ _ _ _ Hlink).
- exact: (link_check_gd_ok _ _ _ _ _ _ _ Hlink).
Qed.

(** All the hypotheses of one side ([Top.vm_ran]) for a closed term. The
    result [r] represents the value [v] that the abstract machine
    computes. [ge], [P] and [v] are variables with an equation, so that
    applying the theorem does not unfold a large program. *)
Theorem vm_ran_check Σ ge P t lam tab vals efuel fuel s' v
    (R := fun gdp => mk_rside lam ak (accumulate_pos P) fw gdp (stop_pos P) (popstop_pos P))
    (Hge : ge = link_env (genv Σ) tab vals) (HP : P = compile_program ge lam)
    (Htab : ctab_of Σ = tab)
    (Htrans : vm_lambda_of_term Σ (ctab_get tab) t = Some lam)
    (Hlink : link_check efuel fuel (genv Σ) tab vals 0 lam = true)
    (Hload : Load.load_check (pg_code P) (pg_globals P) (accumulate_pos P) (Values.Vint 0) = true)
    (Hrun : Load.run_check fuel (pg_code P) (pg_globals P)
              (Machine.mkState (Values.Cpos 0) nil (Values.Vint 0) (Values.Vint 0) 0 nil) = Some s')
    (Hv : Machine.st_accu s' = v) :
  exists gdp σ0 σ1 r m',
    vm_ran Σ ge dec [] t (R gdp) σ0 σ1 r /\
    Repr.repr_val (accumulate_pos P) fw m' (Model.st_heap σ1) v r.
Proof.
subst ge P v.
have Hside gdp := side_ok_dec Σ tab vals lam _ _ _ efuel fuel _ gdp Htab Hlink Hload
  (stop_pos_at _ _) (popstop_pos_at _ _).
have Hwf := link_check_wf _ _ _ _ _ _ _ Hlink.
have Htr : vm_lambda_of_term Σ (ccode Σ) t = Some lam.
  by rw -Htrans -Htab ctab_of_ccode.
have [gdp [σ0 [σ1 [r [m' [H [_ [Hr _]]]]]]]] := vm_ran_load Σ _ dec [] t lam ak _ fw _ _
  _ 0 fuel s' Htr Hwf (fv_loaded_closed _ _ _ _ _ Hwf) Hside fw_int Hload Hrun.
by exists gdp, σ0, σ1, r, m'.
Qed.
End Keys.

(** Inductive types without universe polymorphism, by computation. *)
Definition mono_check (Σ : global_env) : bool :=
  forallb (fun d => match d.2 with
    | PCUICEnvironment.InductiveDecl m => match PCUICEnvironment.ind_universes m with Monomorphic_ctx => true | _ => false end
    | _ => true end) (PCUICEnvironment.declarations Σ).

Lemma mono_check_ok (Σ : global_env_ext) : mono_check Σ.1 -> mono_inds Σ.
Proof.
move=> /forallb_forall H ind mdecl idecl [Hin _]; move: (H _ Hin) => /=.
by case: PCUICEnvironment.ind_universes.
Qed.

