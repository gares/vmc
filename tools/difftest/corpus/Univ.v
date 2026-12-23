(** Differential test, corpus 12: universe-polymorphic constants and sorts. *)

Declare ML Module "vmc.difftest-plugin".

Universe g w.
Constraint g < w.
Inductive bn := BN (b : bool) (n : nat).

Polymorphic Definition pid@{u} (A : Type@{u}) (x : A) : A := x.
Polymorphic Definition ptwice@{u} (A : Type@{u}) (f : A -> A) (x : A) : A := f (f x).
Polymorphic Definition pfst@{u v} (A : Type@{u}) (B : Type@{v}) (a : A) (b : B) : A := a.
Polymorphic Definition pswap@{u} (A : Type@{u}) (p : bn) : bn :=
  match p with BN b n => BN (negb b) (S n) end.
Polymorphic Axiom pax@{u} : Type@{u}.
Polymorphic Axiom pax_fun@{u} : forall A : Type@{u}, A -> A.

(** Bodies of polymorphic constants: calls with the identity, permuted,
    closed and mixed instances; partial and over-applications. *)
Polymorphic Definition pid_id@{u} (A : Type@{u}) (x : A) : A := pid@{u} A x.
Polymorphic Definition pfst_perm@{u v} (A : Type@{u}) (B : Type@{v}) (a : A) (b : B) : B :=
  pfst@{v u} B A b a.
Polymorphic Definition pid_closed@{u} (A : Type@{u}) (x : A) : nat := pid@{Set} nat 0.
Polymorphic Definition pid_global@{u} (A : Type@{u}) (B : Type@{g}) (b : B) : B := pid@{g} B b.
Polymorphic Definition pfst_mixed@{u} (A : Type@{u}) (B : Type@{g}) (a : A) (b : B) : A :=
  pfst@{u g} A B a b.
Polymorphic Definition pfst_mixed2@{u} (A : Type@{u}) (a : A) : nat :=
  pfst@{Set u} nat A 0 a.
Polymorphic Definition pfst_part@{u} (A : Type@{u}) : A -> A -> A := pfst@{u u} A A.
Polymorphic Definition pid_over@{u} (A : Type@{u}) (f : A -> A) (x : A) : A := pid@{u} (A -> A) f x.
Polymorphic Definition ptwice_id@{u} (A : Type@{u}) : (A -> A) -> A -> A := ptwice@{u} A.
Polymorphic Definition pfst_twice@{u v} (A : Type@{u}) (B : Type@{v}) (a : A) (b : B) : A :=
  pfst@{u v} A B (pfst@{u u} A A a a) b.

(** No arguments; open and closed sorts in polymorphic bodies. *)
Polymorphic Definition pnat@{u} : nat := 3.
Polymorphic Definition ptype@{u} : Type@{u+1} := Type@{u}.
Polymorphic Definition parrow@{u} : Type@{u+1} := Type@{u} -> Type@{u}.
Polymorphic Definition psort_fun@{u} (A : Type@{u}) : Type@{u+1} := Type@{u}.
Polymorphic Definition psort_closed@{u} (A : Type@{u}) : Type@{g+1} := Type@{g}.
Polymorphic Definition psort_set@{u} : Type@{Set+1} := Set.
Polymorphic Definition psorts@{u v} (A : Type@{u}) : Type@{max(u+1,v+1)} := Type@{max(u,v)}.
Polymorphic Definition psort_pair@{u v w | u < w, v < w} : bn -> Type@{w} :=
  fun p => match p return Type@{w} with BN true _ => Type@{u} | BN false _ => Type@{v} end.

(** Aliases: the identity instance (an alias), a permuted instance, a
    closed instance (not aliases). *)
Polymorphic Definition palias@{u} := pid@{u}.
Polymorphic Definition palias2@{u v} := pfst@{u v}.
Polymorphic Definition palias_perm@{u v} := pfst@{v u}.
Definition mono_alias := pid@{Set}.
Definition mono_alias_g := pid@{g}.
Polymorphic Definition palias_ax@{u} := pax@{u}.

(** Polymorphic axioms in bodies: accumulators applied to an instance. *)
Polymorphic Definition pax_use@{u} : Type@{u} := pax@{u}.
Polymorphic Definition pax_app@{u} (A : Type@{u}) (x : A) : A := pax_fun@{u} A x.
Polymorphic Definition pax_closed@{u} (A : Type@{u}) : Type@{Set} := pax@{Set}.

(** Inner closures capture the instance ([FVuniv]): fixpoints, matches,
    lambdas, cofixpoints. *)
Polymorphic Fixpoint prep@{u} (A : Type@{u}) (f : A -> A) (n : nat) (x : A) : A :=
  match n with 0 => pid@{u} A x | S m => f (prep A f m x) end.
Polymorphic Definition pmatch@{u} (A : Type@{u}) (x : A) (b : bool) : A :=
  match b with true => pid@{u} A x | false => x end.
Polymorphic Definition plam@{u} (A : Type@{u}) : A -> A := fun x => pid@{u} A x.
Polymorphic Definition plam_sort@{u} (b : bool) : Type@{u+1} :=
  (fun _ : nat => Type@{u}) 0.
Polymorphic Definition pnested@{u v} (A : Type@{u}) (B : Type@{v}) (a : A) (b : B) : bool -> A :=
  fun c => match c with true => pfst@{u v} A B a b | false => (fun y : A => pid@{u} A y) a end.
Polymorphic Definition pfix_sort@{u v | u < v} (n : nat) : Type@{v} :=
  (fix f (n : nat) : Type@{v} := match n return Type@{v} with 0 => Type@{u} | S m => f m end) n.
Polymorphic Definition pfix_inner@{u} (A : Type@{u}) (x : A) : nat -> A :=
  fix f (n : nat) : A := match n with 0 => pid@{u} A x | S m => f m end.
Polymorphic Definition pperm_inner@{u v} (A : Type@{u}) (B : Type@{v}) (b : B) : A -> B :=
  fun a => pfst@{v u} B A b a.
Polymorphic Definition pmixed_inner@{u} (A : Type@{u}) (B : Type@{g}) (a : A) (b : B) : bool -> A :=
  fun c => if c then pfst@{u g} A B a b else a.
Polymorphic Definition pswap_use@{u} (A : Type@{u}) (p : bn) : bn := pswap@{u} A (pswap@{u} A p).

(** Calls whose arguments are all used (no erased argument). *)
Polymorphic Definition pT@{u} (b : bool) : Type@{u+1} := if b then Type@{u} else (Type@{u} -> Type@{u}).
Polymorphic Definition pT2@{u v w | u < w, v < w} (b : bool) : Type@{w} :=
  if b then Type@{u} else Type@{v}.
Polymorphic Definition pT_id@{u} (b : bool) : Type@{u+1} := pT@{u} b.
Polymorphic Definition pT_g@{u} (b : bool) : Type@{g+1} := pT@{g} b.
Polymorphic Definition pT2_perm@{u v w | u < w, v < w} (b : bool) : Type@{w} := pT2@{v u w} b.
Polymorphic Definition pT2_mixed@{u w | u < w, g < w} (b : bool) : Type@{w} := pT2@{u g w} b.
Polymorphic Definition pT2_inner@{u v w | u < w, v < w} : bool -> bool -> Type@{w} :=
  fun b c => if c then pT2@{u v w} b else pT2@{v u w} b.

VMCDiffBody "body_pT" pT.
VMCDiffBody "body_pT2" pT2.
VMCDiffBody "body_pT_id" pT_id.
VMCDiffBody "body_pT_g" pT_g.
VMCDiffBody "body_pT2_perm" pT2_perm.
VMCDiffBody "body_pT2_mixed" pT2_mixed.
VMCDiffBody "body_pT2_inner" pT2_inner.
VMCDiffBody "body_pid" pid.
VMCDiffBody "body_ptwice" ptwice.
VMCDiffBody "body_pfst" pfst.
VMCDiffBody "body_pswap" pswap.
VMCDiffBody "body_pax" pax.
VMCDiffBody "body_pid_id" pid_id.
VMCDiffBody "body_pfst_perm" pfst_perm.
VMCDiffBody "body_pid_closed" pid_closed.
VMCDiffBody "body_pid_global" pid_global.
VMCDiffBody "body_pfst_mixed" pfst_mixed.
VMCDiffBody "body_pfst_mixed2" pfst_mixed2.
VMCDiffBody "body_pfst_part" pfst_part.
VMCDiffBody "body_pid_over" pid_over.
VMCDiffBody "body_ptwice_id" ptwice_id.
VMCDiffBody "body_pfst_twice" pfst_twice.
VMCDiffBody "body_pnat" pnat.
VMCDiffBody "body_ptype" ptype.
VMCDiffBody "body_parrow" parrow.
VMCDiffBody "body_psort_fun" psort_fun.
VMCDiffBody "body_psort_closed" psort_closed.
VMCDiffBody "body_psort_set" psort_set.
VMCDiffBody "body_psorts" psorts.
VMCDiffBody "body_psort_pair" psort_pair.
VMCDiffBody "body_palias" palias.
VMCDiffBody "body_palias2" palias2.
VMCDiffBody "body_palias_perm" palias_perm.
VMCDiffBody "body_mono_alias" mono_alias.
VMCDiffBody "body_mono_alias_g" mono_alias_g.
VMCDiffBody "body_palias_ax" palias_ax.
VMCDiffBody "body_pax_use" pax_use.
VMCDiffBody "body_pax_app" pax_app.
VMCDiffBody "body_pax_closed" pax_closed.
VMCDiffBody "body_prep" prep.
VMCDiffBody "body_pmatch" pmatch.
VMCDiffBody "body_plam" plam.
VMCDiffBody "body_plam_sort" plam_sort.
VMCDiffBody "body_pnested" pnested.
VMCDiffBody "body_pfix_sort" pfix_sort.
VMCDiffBody "body_pfix_inner" pfix_inner.
VMCDiffBody "body_pperm_inner" pperm_inner.
VMCDiffBody "body_pmixed_inner" pmixed_inner.
VMCDiffBody "body_pswap_use" pswap_use.

(** Top-level terms (the [Global] mode): closed instances, closed sorts. *)
VMCDiff "call_set" (pid@{Set} nat 0).
VMCDiff "call_global" (pid@{g} bn (BN true 0)).
VMCDiff "call_partial" (pid@{Set} nat).
VMCDiff "call_head" (@pid@{Set}).
VMCDiff "call_over" (pid@{Set} (nat -> nat) S 0).
VMCDiff "call_two_levels" (pfst@{Set g} nat bn 0 (BN true 0)).
VMCDiff "call_noarg" (pnat@{Set}).
VMCDiff "call_noarg_g" (pnat@{g}).
VMCDiff "call_ptype" (ptype@{g}).
VMCDiff "call_alias" (palias@{Set} nat 0).
VMCDiff "call_alias_perm" (palias_perm@{Set g} bn nat (BN true 0) 0).
VMCDiff "call_mono_alias" (mono_alias nat 0).
VMCDiff "call_ax" (pax@{Set}).
VMCDiff "call_ax_g" (pax@{g}).
VMCDiff "call_ax_fun" (pax_fun@{Set} nat 0).
VMCDiff "call_prep" (prep@{Set} nat S 2 0).
VMCDiff "call_nested" (pnested@{Set g} nat bn 0 (BN true 0) true).
VMCDiff "call_pswap" (pswap@{g} nat (BN true 0)).
VMCDiff "sort_closed_g" Type@{g}.
VMCDiff "sort_closed_set" Set.
VMCDiff "sort_closed_arrow" (Type@{g} -> Type@{g}).
VMCDiffOpen 1 "open_call" (fun n : nat => pid@{Set} nat n).
VMCDiffOpen 1 "open_inner" (fun n : nat => fun m : nat => pfst@{Set g} nat bn n (BN true m)).
VMCDiffOpen 1 "open_ax" (fun n : nat => fun m : nat => pax_fun@{Set} nat m).

(** Lets: also the model's own translation ([translation] lines). *)
VMCDiff "let_pT" (let x := pT@{Set} true in (x, pT2_perm@{g Set w} false)).
VMCDiff "let_pid" (let x := pid@{Set} nat 0 in pfst@{Set g} nat bn x (BN true x)).
VMCDiff "let_ax" (let x := pax@{g} in (pax_fun@{Set} nat 0, x)).
VMCDiffOpen 1 "let_open" (fun n : nat => let f := pT2_mixed@{Set w} in f (Nat.eqb n 0)).

(** Universe-polymorphic inductive types: outside the model. *)
Polymorphic Inductive pbox@{u} (A : Type@{u}) : Type@{u} := PBox (a : A).
Polymorphic Definition punbox@{u} (A : Type@{u}) (b : pbox@{u} A) : A :=
  match b with PBox _ a => a end.
VMCDiff "ind_poly_type" (pbox@{Set} nat).
VMCDiff "ind_poly_ctor" (PBox@{Set} nat 0).
VMCDiffBody "body_punbox" punbox.

VMCDiffSummary.
