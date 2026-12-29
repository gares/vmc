(** * L3: the machine with primitive arrays

    [vm_step_pa prog lit acc gdp] extends [ModelInt63.vm_step_pi] with:
    - the handlers CHECKCAMLCALL1, CHECKCAMLCALL2, CHECKCAMLCALL2_1 and
      CHECKCAMLCALL3_1 ([hpa_call]: [RulesParraySpec.ccall_step], the
      postcondition of their C handlers);
    - the adoption of a literal ([hpa_adopt]): MAKEBLOCK1 0 at a position
      of the ghost table [lit] of the code (the handles of the
      non-constant literals, [Machine.clit]) builds the handle as the C
      does, and its three blocks become one array handle
      ([ModelParray.parray_adopt]). There, the block [k] in [accu] (built by
      the MAKEBLOCK2 0 just before) and the block [ar] of the elements are
      reached from nothing else ([adopt_ok]). The plain MAKEBLOCK1 is
      excluded at those positions ([adopt_at]), as L2 decodes it as
      [Imkparray] there.

    The table [lit] is ghost: the C code does not read it. The loop adopts
    after the C handler of MAKEBLOCK1 (whose step is [Model.h_makeblock_n]),
    by the trusted [parray_adopt]. *)
From Stdlib Require Import ssreflect.
From Stdlib Require Import ZArith Lia.
From stdpp Require Import base list gmap relations.
From VMC.Spec Require Import ArrOps.
From VMC.Machine Require Import Opcodes Capacity.
From VMC.Repr Require Import Model Loop ModelCofix ModelInt63 ModelParray RulesParraySpec.
From VMC.Repr Require Types.
Local Open Scope Z_scope.

(** The number of arguments and of tested arguments of a handler. *)
Definition camlcall_kn (op : opcode) : option (nat * nat) :=
  match op with
  | CHECKCAMLCALL1 => Some (1%nat, 1%nat)
  | CHECKCAMLCALL2 => Some (2%nat, 2%nat)
  | CHECKCAMLCALL2_1 => Some (2%nat, 1%nat)
  | CHECKCAMLCALL3_1 => Some (3%nat, 2%nat)
  | _ => None
  end.

(** No word of [ws] and no field of a block of [h] other than [own] points
    to [t]. *)
Definition no_ref (ws : list word) (h : gmap blk block) (own : option blk) (t : blk) : Prop :=
  (∀ w, w ∈ ws → word_blk w ≠ Some t) ∧
  (∀ b bl w, h !! b = Some bl → Some b ≠ own → w ∈ bl.(blk_fields) → word_blk w ≠ Some t).

(** The blocks of a literal before its adoption, with [accu = WPtr k]:
    [k] is reached from [accu] only, the block of the elements, if any,
    from the first field of [k] only. *)
Definition adopt_ok (roots : list word) (h : gmap blk block) (k : blk) (war d : word) : Prop :=
  no_ref roots h None k ∧
  ∀ ar, war = WPtr ar → no_ref (WPtr k :: d :: roots) (delete k h) None ar.

(** MAKEBLOCK1 0 at a position of [lit] (state after the opcode fetch). *)
Definition adopt_at (prog : list Z) (lit : list Z) (op : opcode) (σ : state) : Prop :=
  op = MAKEBLOCK1 ∧ σ.(st_pc) - 1 ∈ lit ∧ operand prog σ.(st_pc) = Some 0.

(** The invariant of the runs that adoption needs, on the state [σ]
    before the fetch: at an adoption position, the block [k] in [accu] and
    the block of its elements are reached from nothing else ([adopt_ok]). *)
Definition adopt_inv (prog : list Z) (lit : list Z) (gdp : iroots) (σ : state) : Prop :=
  adopt_at prog lit MAKEBLOCK1 (fetched σ) →
  ∀ k war d, σ.(st_accu) = WPtr k → σ.(st_heap) !! k = Some (Block 0 [war; d]) →
    adopt_ok (σ.(st_stack) ++ σ.(st_env) :: ir_list gdp) σ.(st_heap) k war d.

Inductive handler_pa (prog : list Z) (lit : list Z) (acc : Z) (gdp : iroots) :
    opcode → state → state → Prop :=
| hpa_pi op σ σ' :
    ¬ adopt_at prog lit op σ → handler_pi prog acc gdp op σ σ' →
    handler_pa prog lit acc gdp op σ σ'
| hpa_adopt pc stk env x h k war d l b :
    pc - 1 ∈ lit → operand prog pc = Some 0 →
    h !! k = Some (Block 0 [war; d]) → arr_elems h war = Some l →
    adopt_ok (stk ++ env :: ir_list gdp) h k war d →
    h !! b = None →
    handler_pa prog lit acc gdp MAKEBLOCK1 (St pc stk (WPtr k) env x h)
      (St (pc + 1) stk (WPtr b) env x
         (<[b := Block parray_tag (d :: l)]>
            (delete k (match war with WPtr ar => delete ar h | _ => h end))))
| hpa_call op k nt σ σ' :
    camlcall_kn op = Some (k, nt) → ccall_step prog gdp k nt σ σ' →
    handler_pa prog lit acc gdp op σ σ'.

Definition step_pa (prog : list Z) (lit : list Z) (acc : Z) (gdp : iroots) (σ σ' : state) : Prop :=
  ∃ op, operand prog σ.(st_pc) = Some (Z.of_nat (opcode_number op)) ∧
        handler_pa prog lit acc gdp op (fetched σ) σ'.

Definition vm_step_pa (prog : list Z) (lit : list Z) (acc : Z) (gdp : iroots) (σ σ' : state) : Prop :=
  step_pa prog lit acc gdp σ σ' ∨ gc_step_full gdp σ σ'.

(** Without literals, the machine is [vm_step_pi] with the calls. *)
Lemma vm_step_pi_pa prog lit acc gdp σ σ' :
  (∀ op, ¬ adopt_at prog lit op (fetched σ)) →
  vm_step_pi prog acc gdp σ σ' → vm_step_pa prog lit acc gdp σ σ'.
Proof.
  move=> Hn [[op [Hop Hh]]|Hgc]; [left; exists op; split=> //; exact: hpa_pi|by right].
Qed.

(** ** The hypothesis of a loop with the handlers of primitive arrays

    As [ModelInt63.vm_safe_pi], on the runs of [cap_step_pa]. The calls
    pop their stack arguments: they never grow the stack. *)
Inductive cap_step_pa (prog : list Z) (lit : list Z) (acc : Z) (gdp : iroots) :
    state * nat → state * nat → Prop :=
| cappa_handler σ σ' op c :
    operand prog σ.(st_pc) = Some (Z.of_nat (opcode_number op)) →
    handler_pa prog lit acc gdp op (fetched σ) σ' →
    cap_step_pa prog lit acc gdp (σ, c)
      (σ', check_bump op (default 0 (operand prog (σ.(st_pc) + 1)))
             (length σ.(st_stack)) (length σ'.(st_stack)) c)
| cappa_gc σ σ' c : gc_step_full gdp σ σ' → cap_step_pa prog lit acc gdp (σ, c) (σ', c).

Lemma cap_step_pa_vm_step prog lit acc gdp x y :
  cap_step_pa prog lit acc gdp x y → vm_step_pa prog lit acc gdp x.1 y.1.
Proof. case=> [σ σ' op c Hop Hh|σ σ' c Hgc]; [left; by exists op|by right]. Qed.

Definition camlcall_ops : list opcode :=
  [CHECKCAMLCALL1; CHECKCAMLCALL2; CHECKCAMLCALL2_1; CHECKCAMLCALL3_1].

Definition loop_ops_pa : list opcode := loop_ops_pi ++ camlcall_ops.

(** The conditions of the C code: those of [c_ok_pi], and on a call the
    stack arguments, which the C reads before the tests decide, and the
    words it tests, which [Is_accu] reads ([arr_tested]). *)
Definition c_ok_pa (prog : list Z) (op : opcode) (σ : state) : Prop :=
  c_ok_pi prog op σ ∧
  ∀ k nt, camlcall_kn op = Some (k, nt) →
    (k - 1 ≤ length σ.(st_stack))%nat ∧
    Forall (arr_tested σ.(st_heap)) (take nt (σ.(st_accu) :: σ.(st_stack))).

Definition vm_safe_pa_def (prog : list Z) (lit : list Z) (acc : Z) (gdp : iroots) (cap : nat)
    (σ0 : state) : Prop :=
  ∀ σ c, rtc (cap_step_pa prog lit acc gdp) (σ0, cap) (σ, c) → Z.of_nat c < Types.stack_max →
    (length σ.(st_stack) + 6 ≤ c)%nat ∧
    (final prog σ σ.(st_accu) ∨
     ∃ op σ', op ∈ loop_ops_pa ∧ operand prog σ.(st_pc) = Some (Z.of_nat (opcode_number op)) ∧
              handler_pa prog lit acc gdp op (fetched σ) σ' ∧ c_ok_pa prog op (fetched σ) ∧
              (op = CLOSURECOFIX → ∀ nf, operand prog (σ.(st_pc) + 1) = Some nf →
                 (length σ.(st_stack) + (Z.to_nat nf + 2) + 6 ≤ c)%nat) ∧
              (op ≠ RESTART → ∀ σ'', handler_pa prog lit acc gdp op (fetched σ) σ'' →
                 ¬ grows op σ σ'' → (length σ''.(st_stack) + 6 ≤ c)%nat) ∧
              (∀ σ'', handler_pa prog lit acc gdp op (fetched σ) σ'' →
                 0 ≤ σ''.(st_pc) ∧ (Z.to_nat σ''.(st_pc) < length prog)%nat)).
(* Sealed, as [vm_safe_pi]. *)
Definition vm_safe_pa_aux : seal (@vm_safe_pa_def). Proof. by eexists. Qed.
Definition vm_safe_pa := vm_safe_pa_aux.(unseal).
Lemma vm_safe_pa_unseal : @vm_safe_pa = @vm_safe_pa_def.
Proof. exact: vm_safe_pa_aux.(seal_eq). Qed.
