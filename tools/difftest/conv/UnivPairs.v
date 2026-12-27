(** Differential test of the conversion test (scripts/convdiff.sh) on
    universe-polymorphic constants and the sorts of their bodies. *)

Declare ML Module "vmc.difftest-plugin".

Universe g h w.
Constraint g < w.
Constraint h = g.

Polymorphic Definition pid@{u} (A : Type@{u}) (x : A) : A := x.
Polymorphic Definition pfst@{u v} (A : Type@{u}) (B : Type@{v}) (a : A) (b : B) : A := a.
Polymorphic Axiom pax@{u} : Type@{u}.
Polymorphic Axiom pax_fun@{u} : forall A : Type@{u}, A -> A.
Polymorphic Axiom pax2@{u v} : Type@{max(u,v)}.
Polymorphic Definition palias@{u} := pid@{u}.
Polymorphic Definition palias_ax@{u} := pax@{u}.
Polymorphic Definition ptype@{u} : Type@{u+1} := Type@{u}.
Polymorphic Definition psort_fun@{u} (A : Type@{u}) : Type@{u+1} := Type@{u}.
Polymorphic Definition pT@{u} (b : bool) : Type@{u+1} := if b then Type@{u} else (Type@{u} -> Type@{u}).
Polymorphic Definition pT2@{u v w | u < w, v < w} (b : bool) : Type@{w} :=
  if b then Type@{u} else Type@{v}.
Polymorphic Definition pT_id@{u} (b : bool) : Type@{u+1} := pT@{u} b.
Polymorphic Definition pT_g@{u} (b : bool) : Type@{g+1} := pT@{g} b.
Polymorphic Definition pT2_perm@{u v w | u < w, v < w} (b : bool) : Type@{w} := pT2@{v u w} b.
Polymorphic Definition pT2_mixed@{u w | u < w, g < w} (b : bool) : Type@{w} := pT2@{u g w} b.
Polymorphic Definition pax_in@{u} (A : Type@{u}) (x : A) : A := pax_fun@{u} A x.
Polymorphic Definition pax_lam@{u v | u < v} : Type@{u} -> Type@{u} := fun X => pax_fun@{v} Type@{u} X.

(** The same polymorphic axiom at equal, different and constrained-equal
    universes, alone and applied. *)
VMCConv "ax_same" pax@{Set} with pax@{Set}.
VMCConv "ax_same_g" pax@{g} with pax@{g}.
VMCConv "ax_diff" pax@{Set} with pax@{g}.
VMCConv "ax_diff_rev" pax@{g} with pax@{Set}.
VMCConv "ax_constrained" pax@{g} with pax@{h}.
VMCConv "ax_diff_w" pax@{g} with pax@{w}.
VMCConv "ax2_same" pax2@{Set g} with pax2@{Set g}.
VMCConv "ax2_perm" pax2@{Set g} with pax2@{g Set}.
VMCConv "ax2_constrained" pax2@{g Set} with pax2@{h Set}.
VMCConv "ax_fun_same" (pax_fun@{Set} nat 0) with (pax_fun@{Set} nat 0).
VMCConv "ax_fun_diff" (pax_fun@{Set} nat 0) with (pax_fun@{g} nat 0).
VMCConv "ax_fun_constrained" (pax_fun@{g} nat 0) with (pax_fun@{h} nat 0).
VMCConv "ax_fun_args" (pax_fun@{Set} nat 0) with (pax_fun@{Set} nat 1).
VMCConv "ax_fun_partial" (pax_fun@{Set} nat) with (pax_fun@{Set} nat).
VMCConv "ax_fun_partial_diff" (pax_fun@{Set} nat) with (pax_fun@{g} nat).
VMCConv "ax_under" (fun x : nat => pax_fun@{Set} nat x) with (fun x : nat => pax_fun@{Set} nat x).
VMCConv "ax_under_diff" (fun x : nat => pax_fun@{Set} nat x) with (fun x : nat => pax_fun@{g} nat x).
VMCConv "ax_alias" palias_ax@{Set} with pax@{Set}.
VMCConv "ax_alias_diff" palias_ax@{g} with pax@{Set}.
VMCConv "ax_in_body" (pax_in@{Set} nat 0) with (pax_fun@{Set} nat 0).
VMCConv "ax_in_body_diff" (pax_in@{g} nat 0) with (pax_fun@{Set} nat 0).
VMCConv "ax_in_body_constrained" (pax_in@{g} nat 0) with (pax_fun@{h} nat 0).
VMCConv "ax_lam" (pax_lam@{Set g} nat) with (pax_fun@{g} Set nat).
VMCConv "ax_lam_diff" (pax_lam@{Set g} nat) with (pax_fun@{w} Set nat).

(** Sorts produced inside polymorphic bodies (instantiated sort
    accumulators), against closed sorts. *)
VMCConv "sort_ptype" ptype@{Set} with Set.
VMCConv "sort_ptype_g" ptype@{g} with Type@{g}.
VMCConv "sort_ptype_h" ptype@{g} with Type@{h}.
VMCConv "sort_ptype_both" ptype@{g} with ptype@{h}.
VMCConv "sort_ptype_diff" ptype@{g} with ptype@{w}.
VMCConv "sort_ptype_set_g" ptype@{Set} with Type@{g}.
VMCConv "sort_ptype_g_set" ptype@{g} with Set.
VMCConv "sort_fun" (psort_fun@{g} nat) with Type@{g}.
VMCConv "sort_fun_diff" (psort_fun@{g} nat) with Type@{w}.
VMCConv "sort_pT" (pT@{g} true) with Type@{g}.
VMCConv "sort_pT_arrow" (pT@{g} false) with (Type@{g} -> Type@{g}).
VMCConv "sort_pT_arrow_diff" (pT@{g} false) with (Type@{g} -> Type@{w}).
VMCConv "sort_pT2" (pT2@{Set g w} true) with Set.
VMCConv "sort_pT2_v" (pT2@{Set g w} false) with Type@{g}.
VMCConv "sort_pT_id" (pT_id@{g} true) with Type@{g}.
VMCConv "sort_pT_g" (pT_g@{Set} true) with Type@{g}.
VMCConv "sort_pT2_perm" (pT2_perm@{g Set w} true) with Set.
VMCConv "sort_pT2_perm_diff" (pT2_perm@{g Set w} true) with Type@{g}.
VMCConv "sort_pT2_mixed" (pT2_mixed@{Set w} false) with Type@{g}.
VMCConv "sort_pT2_mixed_h" (pT2_mixed@{Set w} false) with Type@{h}.
VMCConv "sort_prod" (ptype@{Set} -> ptype@{Set}) with (Set -> Set).
VMCConv "sort_under" (fun b : bool => pT@{g} b) with (fun b : bool => pT@{h} b).
VMCConv "sort_under_diff" (fun b : bool => pT@{g} b) with (fun b : bool => pT@{w} b).

(** Cumulativity on sorts of polymorphic bodies (CONV: no; CUMUL: yes). *)
VMCConv "cumul_set_g" ptype@{Set} with ptype@{g}.
VMCConv "cumul_g_w" ptype@{g} with ptype@{w}.
VMCConv "cumul_w_g" ptype@{w} with ptype@{g}.
VMCConv "cumul_pT_g_w" (pT@{g} true) with Type@{w}.
VMCConv "cumul_codomain" (nat -> ptype@{g}) with (nat -> ptype@{w}).
VMCConv "cumul_domain" (ptype@{g} -> nat) with (ptype@{w} -> nat).
VMCConv "cumul_pT2" (pT2@{Set g w} false) with (pT2@{g Set w} true).

(** Polymorphic constants unfolding to equal values. *)
VMCConv "unfold_pid" (pid@{Set} nat 0) with 0.
VMCConv "unfold_pid_diff" (pid@{Set} nat 0) with 1.
VMCConv "unfold_pid_inst" (pid@{Set} nat 0) with (pid@{g} nat 0).
VMCConv "unfold_pfst" (pfst@{Set g} nat bool 0 true) with 0.
VMCConv "unfold_pfst_perm" (pfst@{Set g} nat bool 0 true) with (pfst@{g Set} nat bool 0 true).
VMCConv "unfold_alias" (palias@{Set} nat 0) with (pid@{Set} nat 0).
VMCConv "unfold_closure" (pid@{Set} nat) with (fun x : nat => x).
VMCConv "unfold_closure_inst" (pid@{Set} nat) with (pid@{g} nat).
VMCConv "unfold_head" (@pid@{Set}) with (@palias@{Set}).
VMCConv "unfold_head_inst" (@pid@{Set}) with (@pid@{g}).
VMCConv "unfold_partial" (pfst@{Set Set} nat nat 0) with (fun _ : nat => 0).

(** Universe-polymorphic inductive types (more in PolyIndPairs.v). *)
Polymorphic Inductive pbox@{u} (A : Type@{u}) : Type@{u} := PBox (a : A).
VMCConv "ind_poly" (pbox@{Set} nat) with (pbox@{Set} nat).
VMCConv "ind_poly_ctor" (PBox@{Set} nat 0) with (PBox@{Set} nat 0).

VMCConvSummary.
