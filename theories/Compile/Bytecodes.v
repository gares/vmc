(** * Symbolic bytecode of the compiler

    A Rocq copy of the part of [Vmbytecodes.instruction]
    (rocq/kernel/vmbytecodes.mli) that [compile_lam] emits on the lambda IR
    (theories/Lambda/Syntax.v), plus the switch annotation
    [Vmvalues.annot_switch] (rocq/kernel/vmvalues.mli:50-53).

    [Kprim] is restricted to the operations on primitive integers of
    [PrimOps.prim_op]; [Kcamlprim] to the operations on primitive arrays
    ([ArrOps.arr_op]). [Kbranch] is emitted only at the end of the
    fallback code of an OCaml call ([make_branch]).
    Deviation (ghost): [Kmkparray] is OCaml's [Kmakeblock (1, 0)] when it
    builds the handle of a non-constant array literal (the last block of
    [Genlambda.unsafe_mkPArray]). It is emitted as [MAKEBLOCK1 0], as
    [Kmakeblock 1 0]; the emitter records its positions, the ghost table
    of literal handles of the code (Emit.v), since [MAKEBLOCK1 0] also
    builds other blocks (products, element blocks of one element).
    [Ksequence] is not an instruction here: the compiled program is kept as
    the list of its code segments (main code, then the function codes), see
    Bytegen.v. Structured constants are [Const_b0] (constant
    constructors), [Const_sort] and [Const_ind] (sorts and inductive
    types), [Const_val] (pre-built blocks), [Const_uint] (primitive
    integers), [Const_univ_instance] (closed universe instances) and
    [Const_blob] (the elements of a constant array literal).
    Universe instances have no sort qualities (MetaRocq's instances are
    lists of levels). *)

From Stdlib Require Import List ZArith.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From Corelib Require PrimInt63.
From VMC.Spec Require Import PrimOps ArrOps.
From VMC.Lambda Require Import Syntax.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

(** [Vmbytecodes.Label.t]. OCaml's labels are [int]s from 0
    ([Label.create], vmbytecodes.ml:21-28); [Label.no] (-1) only fills
    arrays before their entries are set, which the port does not need. *)
Definition label := nat.

(** [Vmvalues.reloc_table]: the [(tag, arity)] of each constructor, in
    declaration order. *)
Definition reloc_table := list (nat * nat).

(** [Vmvalues.annot_switch] (vmvalues.ml:64-65). *)
Record annot_switch := mk_annot_switch {
  rtbl : reloc_table;
  tailcall : bool;
  max_stack_size : nat }.

(** [Vmvalues.structured_constant], restricted to [Const_b0] (the tag of a
    constant constructor), [Const_sort], [Const_ind], [Const_val] (a
    pre-built constant block, [Lval]), [Const_uint],
    [Const_univ_instance] and [Const_blob es]: the [Const_val] of the
    block of tag 0 holding the elements [es] of a constant array literal
    ([Vmlambda.as_value 0], hash-consed; [Atom(0)] when [es] is empty,
    that is [Vblock 0 []] in L2, as for a MAKEBLOCK of size 0),
    a separate constructor since [SCblock] carries constructor tags. *)
Inductive structured_constant :=
| Const_b0 (tag : nat)
| Const_sort (s : sort)
| Const_ind (ind : inductive)
| Const_val (c : sconst)
| Const_uint (i : PrimInt63.int)
| Const_univ_instance (u : list Level.t)
| Const_blob (es : list sconst).

(** [Vmbytecodes.instruction], restricted to the slice. The comments are
    those of vmbytecodes.mli. *)
Inductive instruction :=
| Klabel (l : label)
| Kacc (n : nat)                          (* accu = sp[n] *)
| Kenvacc (n : nat)                       (* accu = rocq_env[n] *)
| Kpush                                   (* sp = accu :: sp *)
| Kpop (n : nat)                          (* sp = skipn n sp *)
| Kpush_retaddr (l : label)               (* sp = pc :: rocq_env :: rocq_extra_args :: sp ; rocq_extra_args = 0 *)
| Kshort_apply (n : nat)                  (* number of arguments (arguments on top of stack) *)
| Kapply (n : nat)                        (* number of arguments (arguments on top of stack) *)
| Kappterm (n sz : nat)                   (* number of arguments, slot size *)
| Kreturn (n : nat)                       (* slot size *)
| Kjump
| Krestart
| Kgrab (n : Z)                           (* number of arguments; -1 for a fixpoint
                                             body without a leading lambda *)
| Koffsetclosure (n : nat)               (* accu = rocq_env - 3n words *)
| Kclosure (l : label) (nfv : nat)        (* label, number of free variables *)
| Kgrabrec (n : nat)                      (* rec arg *)
| Kclosurerec (nfv init : nat) (lbl_types lbl_bodies : list label)
                                          (* nb fv, init, lbls types, lbls bodies *)
| Kclosurecofix (nfv init : nat) (lbl_types lbl_bodies : list label)
                                          (* nb fv, init, lbls types, lbls bodies *)
| Kconst (c : structured_constant)
| Kmakeblock (size : nat) (tag : nat)     (* allocate an ocaml block. Index 0 is accu,
                                             all others are popped from the top of the stack *)
| Kmakeswitchblock (typlbl swlbl : label) (annot : annot_switch) (sz : nat)
| Kswitch (consts blocks : list label)
| Kpushfields (n : nat)
| Kfield (n : nat)                        (* accu = accu[n] *)
| Ksetfield (n : nat)                     (* accu[n] = sp[0] ; sp = pop sp *)
| Kstop
| Kensurestackcapacity (n : nat)
| Kproj (n : nat)                         (* index of the projected field *)
| Ksubstinstance (u : list Level.t)       (* accu = u with its variables substituted
                                             by the levels of the instance accu *)
| Kgetglobal (kn : kername)               (* accu = the global data of constant kn *)
| Kprim (op : prim_op) (kn : kername)     (* CHECK<OP>INT63: the operation on accu and
                                             sp[0], or the call of constant kn *)
| Kbranch (l : label)                     (* jump to label *)
| Kcamlprim (op : arr_op) (l : label)     (* CHECKCAMLCALL*: the OCaml function of op on
                                             accu and the stack, or a jump to l when
                                             a tested argument is an accumulator *)
| Kmkparray                               (* MAKEBLOCK1 0 building the handle of a
                                             non-constant array literal *).

Abbreviation bytecodes := (list instruction).

(** ** Decidable equalities (needed by the relocation table of the emitter,
    which shares equal annotations as [Hashtbl] does in vmemitcodes.ml) *)

Definition eqb_reloc_table (t1 t2 : reloc_table) : bool :=
  forallb2 (fun '(a1, b1) '(a2, b2) => (a1 =? a2) && (b1 =? b2)) t1 t2
  && (#|t1| =? #|t2|).

(** [Vmvalues.eq_structured_values] on structured constants: structural
    equality. *)
Fixpoint eqb_sconst (c1 c2 : sconst) : bool :=
  match c1, c2 with
  | SCint t1, SCint t2 => t1 =? t2
  | SCuint i1, SCuint i2 => PrimInt63.eqb i1 i2
  | SCblock t1 a1, SCblock t2 a2 =>
      (t1 =? t2) &&
      (fix eqs (a1 a2 : list sconst) : bool :=
         match a1, a2 with
         | [], [] => true
         | c1 :: a1, c2 :: a2 => eqb_sconst c1 c2 && eqs a1 a2
         | _, _ => false
         end) a1 a2
  | _, _ => false
  end.

(** [Vmvalues.eq_structured_constant] on the constants of the port. *)
Definition eqb_structured_constant (c1 c2 : structured_constant) : bool :=
  match c1, c2 with
  | Const_b0 t1, Const_b0 t2 => t1 =? t2
  | Const_sort s1, Const_sort s2 => eqb s1 s2
  | Const_ind i1, Const_ind i2 => eqb i1 i2
  | Const_val v1, Const_val v2 => eqb_sconst v1 v2
  | Const_uint i1, Const_uint i2 => PrimInt63.eqb i1 i2
  | Const_univ_instance u1, Const_univ_instance u2 => eqb u1 u2
  | Const_blob es1, Const_blob es2 => eqb_sconst (SCblock 0 es1) (SCblock 0 es2)
  | _, _ => false
  end.

Definition eqb_annot_switch (a1 a2 : annot_switch) : bool :=
  eqb_reloc_table (rtbl a1) (rtbl a2) && Bool.eqb (tailcall a1) (tailcall a2)
  && (max_stack_size a1 =? max_stack_size a2).
