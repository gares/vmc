(** * Automation for forcing a cofixpoint (c/src/vm_force.c)

    Imported by vm_force.c for its proofs: [force_cofix_side], the side
    conditions of the cofixpoint cases of MAKESWITCHBLOCK and PROJ that
    the generic solvers leave: [handler_z], the closure of the body
    ([ModelCofix.cofix_body]) and the code it points to. *)
From refinedc.typing Require Import typing.
From Stdlib Require Import ssreflect.
From VMC.Machine Require Import Opcodes.
From VMC.Repr Require Import Model ModelSlice ModelCofix Types Rules RulesSlice RulesExt2.
Local Open Scope Z_scope.

Lemma operand_lookup_succ prog i n :
  0 ≤ i → prog !! (Z.to_nat i + 1)%nat = Some n → operand prog (i + 1) = Some n.
Proof. move=> ? H. apply: operand_lookup; first lia. by rw Z2Nat.inj_add // Nat.add_comm. Qed.

(** [cofix_body h (WPtr b)] as the field read off the context. *)
Ltac vm_cofix_body_rw :=
  repeat match goal with
  | H : ?h !! ?b = Some (Block _ ?fa), H' : ?fa !! 0%nat = Some ?f |- context [cofix_body ?h (WPtr ?b)] =>
      rw (cofix_body_eq _ _ _ _ _ H H')
  | H : ?h !! ?b = Some (Block _ ?fa), H' : ?fa !! 0%nat = Some ?f,
    H'' : context [cofix_body ?h (WPtr ?b)] |- _ =>
      rw (cofix_body_eq _ _ _ _ _ H H') in H''
  end.

Ltac vm_force_prem :=
  first [ eassumption | reflexivity | lia
        | (apply: operand_lookup; [lia|eassumption])
        | (apply: operand_lookup_succ; [lia|eassumption])
        | (apply: closure_code_ptr_word; [lia|eassumption|eassumption|eassumption]) ].

Ltac force_cofix_side :=
  try lazymatch goal with |- ∀ _ : Z, handler_z _ _ _ _ _ _ => intros ? end;
  vm_cofix_body_rw; subst;
  first
  [ done
  | lazymatch goal with
    | |- handler_z _ _ _ MAKESWITCHBLOCK _ _ =>
        first [ apply: hz_makeswitchblock_cofixeval; vm_force_prem
              | apply: hz_msb_force; vm_force_prem ]
    | |- handler_z _ _ _ PROJ _ _ =>
        first [ apply: hz_proj_cofixeval; vm_force_prem
              | apply: hz_proj_force; vm_force_prem ]
    | |- closure_code _ _ = Some _ => apply: closure_code_ptr_word; vm_force_prem
    | |- ∃ _, _ => repeat eexists; split_and?; vm_force_prem
    | |- _ = cofix_body _ _ => symmetry; apply: cofix_body_eq; vm_force_prem
    | |- _ = cofix_args _ _ _ => by rw cofix_args_unseal
    | |- tys_le _ _ => rw cofix_args_unseal /cofix_args_def; vm_gap_side
    | |- _ => first [congruence | rw ?length_cofix_args; vm_env_fields_rewrite; first [lia | vm_normalize_lia]]
    end ].
