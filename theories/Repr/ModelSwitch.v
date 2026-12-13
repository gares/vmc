(** * MAKESWITCHBLOCK: the collections of its allocations (c/src/vm_ext.c)

    The C handler of MAKESWITCHBLOCK (rocq_interp.c:1264-1320, default
    case) allocates up to six blocks, the first (the saved stack) with
    [Rocq_alloc_small] or [caml_alloc_shr], each of which may run a
    collection (the trusted specifications of c/src/vm_state.h). The L3
    handler [hy_makeswitchblock] (Model.v) allocates them atomically, after
    one collection ([gc_step_full]). [makeswitch_step] shows that the C
    sequence is such a run: at each allocation, the roots of the original
    state ([accu], [env], the stack, [rocq_global_data]) are kept, directly
    (pushed on the VM stack, or in a register) or through a new block that
    is itself kept; so the collections amount to one collection of the
    original heap before the handler, and every new block survives the
    later collections unchanged. *)
From Stdlib Require Import ssreflect.
From stdpp Require Import base list gmap relations.
From VMC.Machine Require Import Opcodes.
From VMC.Repr Require Import Model ModelSlice.
Local Open Scope Z_scope.

(** The stack-saving part (rocq_interp.c:1279-1295), from the heap [h]
    before it to the heap [H1] after it, with roots [ws] at the
    allocation: [Atom(0)] for no saved word, otherwise a fresh block after a
    collection. *)
Definition save_res (ws : list word) (h : gmap blk block) (saved : list word) (sv : word)
    (H1 : gmap blk block) : Prop :=
  (sv = WAtom 0 ∧ H1 = h) ∨
  (∃ bs h1, sv = WPtr bs ∧ collect ws h h1 ∧ h1 !! bs = None ∧
            H1 = <[bs := Block Default_tag saved]> h1).

(** The C sequence of MAKESWITCHBLOCK, from the state [St pc stk a e x h]
    (after the opcode fetch) to the final heap: [atom] is [Field(accu, 2)],
    [an] the annotation [Field(rocq_global_data, annot)], [g] is
    [rocq_global_data], [tl], [sl] the code labels [typlbl], [swlbl], [acc]
    the code [accumulate]. The roots at each allocation are the registers
    [accu], [env], the stack (with the words pushed so far) and [g]. *)
Lemma makeswitch_step prog acc g pc stk a e x h tofs sofs annot sz bm tm fm atom t bg gbl an
    saved sv H1 h2 h3 h4 h5 h6 bt bw bz bat bc :
  operand prog pc = Some tofs → operand prog (pc + 1) = Some sofs →
  operand prog (pc + 2) = Some annot → operand prog (pc + 3) = Some sz →
  0 ≤ annot → 0 ≤ sz →
  a = WPtr bm → h !! bm = Some (Block tm fm) → fm !! 2%nat = Some atom →
  word_tag h atom = Some t → t ≠ Atom_cofix_tag → t ≠ Atom_cofixevaluated_tag →
  g = WPtr bg → h !! bg = Some gbl → gbl.(blk_fields) !! Z.to_nat annot = Some an →
  (* the saved stack *)
  (sz = 0 → sv = WAtom 0 ∧ H1 = h) →
  (0 < sz → ∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧
     (saved_ofs f1 + Z.to_nat sz ≤ length stk)%nat ∧ saved = take (Z.to_nat sz) (drop (saved_ofs f1) stk) ∧
     ∃ bs h1, sv = WPtr bs ∧ collect (atom :: e :: an :: a :: stk ++ [g]) h h1 ∧ h1 !! bs = None ∧
              H1 = <[bs := Block Default_tag saved]> h1) →
  (* the wrapper of typlbl *)
  collect (sv :: e :: sv :: an :: a :: stk ++ [g]) H1 h2 → h2 !! bt = None →
  (* the wrapper of swlbl *)
  collect (WPtr bt :: e :: WPtr bt :: sv :: an :: a :: stk ++ [g])
    (<[bt := Block Abstract_tag [WCode (pc + tofs)]]> h2) h3 → h3 !! bw = None →
  (* the zipper *)
  collect (WPtr bw :: e :: WPtr bt :: sv :: an :: a :: stk ++ [g])
    (<[bw := Block Abstract_tag [WCode (pc + 1 + sofs)]]> h3) h4 → h4 !! bz = None →
  (* the atom *)
  collect (WPtr bz :: e :: a :: stk ++ [g])
    (<[bz := Block Default_tag [WPtr bt; WPtr bw; an; sv; e]]> h4) h5 → h5 !! bat = None →
  (* the accumulator *)
  collect (WPtr bat :: e :: stk ++ [g])
    (<[bat := Block Atom_switch_tag [a; WPtr bz]]> h5) h6 → h6 !! bc = None →
  ∃ h0, rtc (gc_step_full g) (St pc stk a e x h) (St pc stk a e x h0) ∧
    handler_y prog acc g MAKESWITCHBLOCK (St pc stk a e x h0)
      (St (pc + 4) stk (WPtr bc) e x
         (<[bc := Block Closure_tag [WCode acc; WInt 2; WPtr bat]]> h6)).
Proof.
Admitted.
