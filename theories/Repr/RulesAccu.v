(** * Automation for [step_MAKEACCU] (c/src/vm_ext.c)

    Imported by vm_ext.c for its proofs. It adds hints and tactics only (no
    redefinition of the shared tactics): the block of [rocq_atom_tbl] after
    the allocation's collection (a [CAMLparam] root keeps its block,
    [collect_root]), and the side conditions of the copy loops and of the
    postcondition, whose field 2 is [makeaccu_atom] (ModelY.v). *)
From refinedc.typing Require Import typing.
From VMC.Machine Require Import Opcodes.
From VMC.Repr Require Import Model ModelSlice ModelY Types Rules RulesSlice RulesClosure RulesFix.
Set Default Proof Using "Type".
Local Open Scope Z_scope.

(** [WPtr ba] is a root of the collection when it is the atom table. *)
Ltac vm_ir_in :=
  match goal with Ha : ir_atoms ?g = WPtr ?b |- WPtr ?b ∈ _ =>
    rw -Ha; try unfold ir_list; set_solver end.

(** The atom table after the allocation: [h2 !! ba = h !! ba]. Tried before
    the hint of RulesSave.v (priority 6), whose membership tactic does not
    see through [ir_list]. *)
Global Hint Extern 5 (LiEntails _ _ (li_tactic (vm_find_block ?h2 ?b) _)) =>
  match goal with
  | H : collect ?ws ?h h2, H2 : ?h !! b = Some _, Ha : ir_atoms _ = WPtr b |- _ =>
      eapply vm_find_block_tac;
        [rw (collect_root ws h h2 b H); [first [exact H2 | vm_ir_in] | first [exact H2 | vm_ir_in]] | shelve]
  end : li_entails.

(** [makeaccu_atom] as the field read by the C. *)
Ltac vm_ma_atom :=
  repeat match goal with
  | Hn : ?prog !! Z.to_nat ?pc = Some ?n, Ha : ir_atoms ?g = WPtr ?ba, Hb : ?h !! ?ba = Some _
    |- context [makeaccu_atom ?prog ?g ?h ?pc] =>
      rw (makeaccu_atom_eq prog g h pc n ba _ ltac:(lia) Hn Ha Hb)
  end.

(** Entering the copy loop: fields 0 and 1 uninitialised, field 2 the atom. *)
Ltac vm_ma_entry :=
  vm_ma_atom; vm_lookups; apply: tys_le_eq; rw /blk_tys ?Nat.add_1_r /=; reflexivity.

(** The handler step, from the facts of the precondition and of the
    allocation. *)
Ltac vm_ma_handler :=
  vm_acc_norm;
  first [ (apply: gc_makeaccu; eassumption)
        | (eapply handler_makeaccu2;
           first [ reflexivity | eassumption | lia
                 | (match goal with
                    | Hd : drop ?n ?s = WRet _ :: _ :: WInt _ :: _ |- drop ?k ?s = WRet _ :: _ :: WInt _ :: _ =>
                        let E := fresh "E" in assert (E : k = n) by lia; rw E Hd; repeat f_equal; lia
                    end) ]) ].

(** The precondition [∃ n ba abl, operand _ _ = Some n ∧ ...]. *)
Ltac makeaccu_precondition :=
  lazymatch goal with |- ∃ _ _ _, operand _ _ = Some _ ∧ _ => do 3 eexists end;
  split_and!; first [operand_done | eassumption | lia].
Ltac makeaccu_side := first [ solve [makeaccu_precondition] | solve [vm_ma_entry] | solve [vm_ma_handler] ].
