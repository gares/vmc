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
From stdpp Require Import base list gmap.
From VMC.Spec Require Import ArrOps.
From VMC.Machine Require Import Opcodes.
From VMC.Repr Require Import Model Loop ModelCofix ModelInt63 ModelParray RulesParraySpec.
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
