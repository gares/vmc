(** * L3: the VM conversion test ([vconv.ml]) on memory words

    Rocq's [Vconv.conv_val] (rocq/kernel/vconv.ml) compares two OCaml
    values: heap words, read with [Vmvalues.whd_val] (vmvalues.ml:361-385),
    and re-enters the bytecode interpreter ([Vm.apply_varray],
    [Vm.type_of_switch], [Vm.apply_switch], vm.ml:57-122) to apply
    closures to fresh variables and to run the code of stuck matches.
    This file models that comparison on L3 words (Repr/Model.v): the
    readings are relations on a heap, the re-entries are L3 states built
    from words, run by the C loop's step relation ([vm_step_pa]) to
    [final]. It is independent of L1 and L2; [Refine/ConvL3Sound.v] proves
    that it refines [ConvM.conv_val_m] (hence [Conv.conv_val]) on the L1
    values the words represent.

    ** Values are words in the heap they were read from

    A compared value is a word [w] together with the heap [h] it lives in:
    sub-words read from it are read in the same [h], and the result of a
    re-entry is the word returned by the run together with the final heap
    of that run. In the real VM there is one heap, which runs allocate
    into and the OCaml collector shrinks; but the blocks reachable from a
    word are never written after their initialisation (no handler writes
    to an existing block, [Model.handler_heap_sub]) and the OCaml
    collector keeps every value the OCaml code still holds (the pending
    arguments of [conv_val] are OCaml roots), so the graph reachable from
    a pending word is the same in the heap it was read from and in the
    current one. Each re-entry runs from the heap of the value it applies
    (or of the match it runs), extended by the blocks vm.ml allocates
    for it (fresh variables, the argument of a branch). The two sides
    have their own heaps and code: they are two separate runs of the
    compiler and of the machine (as in the main theorem, Main/Main.v).

    ** The parameters

    - A side ([side]): its bytecode [sd_prog], the position [sd_acc] of the
      static [accumulate] code (L3 has a single code space: as for
      [Slice.prog_acc], the hypothesis of the refinement is that it holds
      ACCUMULATE), the roots [sd_gdp] ([rocq_global_data], [rocq_atom_tbl]), and the
      positions of vm.ml's code fragments [stop] ([sd_stop]) and
      [popstop_code n] ([sd_popstop n]; [None] when the side has no such
      fragment) and [relaccu_code n] ([sd_makeaccu n]), which the real VM
      allocates outside the program and the code image has at its end
      ([Emit.static_code], [Reentry.stop_at], [Reentry.popstop_at],
      [Popstop.makeaccu_pos_at]).
    - The OCaml payloads ([odec]): the VM never inspects the payload of an
      atom ([Aid key], [Aind ind], [Asort s]); [vconv.ml] does. [dec_rel],
      [dec_const], [dec_ind], [dec_sort] read the payload word of an atom
      of tag 0 as the [RelKey n] of a variable or as the [ConstKey kn] of
      a global constant (OCaml's [id_key], vmvalues.ml:248-252: blocks of
      tag 2 and 0), the payload of an atom of tag 1 as an inductive type
      and of tag 2 as a sort ([None] for what is outside the fragment:
      section variables, evars); [dec_level] reads a level of an
      instance (a [Level.t] block, read with [dec_inst]). [dec_rel]
      and [dec_const] read in the heap of the word: the payload [RelKey n]
      is an OCaml block (tag 2, the immediate [n]), which the payloads of
      the atom table [get_atom_rel ()] that MAKEACCU reads are too
      (Values.rel_atom).
    - [sort_conv pb]: [sort_cmp_universes pb] on two sorts (the kernel's
      universe state and its [check]/[fail] callbacks), instantiated with
      [compare_sort Σ pb] as in Lambda/Conv.v.

    ** The model, case by case (vconv.ml)

    - [whd_val3] is [whd_val]: an integer is [W3const]; a block of tag 0
      and two fields a product [W3prod]; a closure whose code is
      ACCUMULATE ([rocq_is_accumulate_code], rocq_values.c:38-44) an
      accumulator, decomposed by [whd_accu3] ([whd_accu],
      vmvalues.ml:296-345) into its head atom and its stack of zippers
      [Z3app] (the arguments of an accumulator, fields 3..) and
      [Z3switch] (the [vswitch] record of a switch atom, tag 5) and
      [Z3fix] (a fixpoint stuck on its recursive argument: the atom of tag
      4, [fix_app_tag], whose field 1 is the closure GRABREC built: the
      fixpoint at its field 2, the arguments from field 3) and [Z3proj]
      (a projection stuck on an accumulator: the atom of tag 3,
      [proj_tag], [[Val_int n | acc]], vmvalues.ml:315-317); another
      closure, pointed to by a [Closure_tag] or an [Infix_tag] pointer
      ([code_of]), by its kind ([rocq_kind_of_closure],
      rocq_values.c:27-36): [VCfun] a function [W3fun], [VCfix] a
      fixpoint [W3fix w w None], [VCfix_partial] (the closure of a partial
      application) [W3fix w f (Some args)] with [f] its field 2 and [args]
      its fields from 3, [VCaccu] (MAKEACCU code: a function of the copy
      [mk_fix_body] makes) the accumulator [Aid (RelKey n)] ([A3rel n],
      [n] the operand of MAKEACCU, [int_tcode (fun_code o) 1]); any other
      block a [W3block].
    - [conv3]/[conv_whd3]: the cases of [conv_whd] (vconv.ml:76-123), in
      the same order: products (domains, then codomains with
      [conv_fun3]); two functions; two integers (equal); two blocks (same
      tag, same size, fields left to right, [conv_args3]); two
      accumulators ([conv_atom3]); two fixpoints, unapplied, or applied to
      as many arguments ([conv_fix3], then the arguments); eta when
      exactly one side is a function ([apply_whd3]: both sides applied to
      the fresh variable [k], compared at [k + 1]; [apply_whd] asserts
      false on the other kinds: no rule).
    - [conv_fix3] is [conv_fix] (vconv.ml:204-212) on the blocks the two
      words point into ([read_fix]: [first_fix], [current_fix], the type
      vector [fix_types] and its size, the info word [rocq_last_fix]
      reads): [check_fix] (the same function, the same number of
      functions, the same recursive arguments: the operand of the GRABREC
      of each function), then [reduce_fix] (vm.ml:89-97): the type codes
      run in the last function of the block with an empty stack
      ([fixtype_st]), and [mk_fix_body] (vmvalues.ml:558-569): a copy of
      the block whose code pointers are [MAKEACCU (k + j)] fragments
      ([set_codes], [makeaccu_at]) and the body closures
      [[c_j + 2 | Val_int 2 | last function of the copy]]
      ([mk_fix_body3]); the types compared at [k] ([conv_tys3]), the bodies
      with [conv_fun3] at [k + n] ([conv_funs3]).
    - [conv_fun3] is [conv_fun] with [decompose_vfun2] (vm.ml:77-83): the
      arity of both closures ([closure_arity3], [rocq_closure_arity],
      rocq_values.c:48-60), [assert (0 < arity)], both applied to [arity]
      fresh variables ([apply_varray]).
    - [conv_atom3] is [conv_atom] (vconv.ml:126-171): inductive types
      (same inductive, same stack shape [compare_stack3], stacks
      [conv_stack3]; for a universe-polymorphic one, [ca3_ind_inst], the
      instances first, as for constants); two [Aid] atoms, compared by [equiv_id_key]
      (vconv.ml:54-59) on their decoded keys: variables ([Aid (RelKey n)],
      same level: the decoded payload or the operand of a [VCaccu]
      closure, [id_level3]) and global constants ([Aid (ConstKey kn)],
      the same decoded constant, [ca3_const]: vconv's [QConstant.equal]
      compares canonical names, which is what the decoder returns), each
      then the same stack shape and the stacks; two universe-polymorphic
      constants ([ca3_const_inst]): their instances, argument 0 of the
      first zipper, decoded ([dec_inst]) and equal level by level
      ([inst_conv3], [Conversion.convert_instances ~flex:false]), then the
      rest of the stack and the other arguments; sorts ([sort_conv],
      stacks ignored; a sort applied to an instance, [A3sort_inst], is
      instantiated by the decoded instance, [sort3]).
    - [conv_stack3] is [conv_stack] (vconv.ml:173-196): arguments
      ([conv_arguments], vconv.ml:224-235: same number, pairwise); two
      stuck matches: [check_switch] (the [rtbl] of the two annotations,
      OCaml's structural equality on the decoded tables), the return types
      ([type_of_switch3]), then each branch ([branch_of_switch],
      vm.ml:124-130: [branch_arg3] then [apply_switch3]) at [k + arity];
      two stuck fixpoints: [conv_fix3], then the arguments; two stuck
      projections: the same index (vconv.ml:192-194).
    - The re-entry states, built as vm.ml builds them (Main/Reentry.v for
      their L2 counterparts): [apply_st] ([apply_varray vf args]: the
      frame [push_ra stop] = [StoreRA(stop); Val_unit; Val_long(0)]
      (rocq_interp.c:2100-2108), the arguments on top, first argument
      topmost ([rocq_push_vstack], rocq_interp.c:2127-2138), then
      [interprete (fun_code vf) vf vf (n - 1)]); [type_st]
      ([type_of_switch]: [push_vstack sw_stk], [interprete sw_type_code
      crazy_val sw_env 0], [crazy_val = Val_int 0]); [branch_st]
      ([apply_switch]: [push_ra stop] then [sw_stk] for a tail switch,
      [sw_stk] then [push_ra (popstop_code #|sw_stk|)] otherwise; then
      [interprete sw_code arg sw_env 0]). The VM stack below is empty:
      vconv.ml calls the interpreter from OCaml, never from inside a run.
      [run3] runs the machine with primitive arrays ([vm_step_pa],
      collections included) to [final] (STOP).
    - Fresh variables ([rel_accu], [Vmvalues.val_of_rel k],
      vmvalues.ml:456-463, built by [obj_of_atom], vmvalues.ml:402-408):
      the accumulator [Closure_tag | accumulate | Val_int 2 | atom] whose
      atom is [Aid (RelKey k)], a block of tag 0 holding the payload.
      [val_of_rel] memoises them in a table, so they may be blocks that
      already exist: a re-entry runs from any heap that extends the
      value's heap ([h ⊆ h0]) and holds the fresh variables it passes.
      That heap has no dangling pointer ([GC.heap_ptrs h0]: the fields of
      its blocks point to its blocks), as every heap of OCaml, the same
      assumption as the collector's ([GC.wf_ptrs]). The re-entry needs
      it: a block of the heap that pointed to no block could point, after
      an allocation, to an array literal that the run adopts, which must
      be referenced from the accumulator only.
    - [branch_arg3] is [Vmvalues.branch_arg] (vmvalues.ml:621-633, Rocq
      9.3.1, with the fix of rocq-prover/rocq PR #22811): [Val_int tag]
      for a constant constructor, a new block of fresh variables
      [k .. k + arity - 1] otherwise (of tag [tag], or of tag 245 with the
      extra tag as field 0 for extended tags).

    ** Deviations from vconv.ml (all on inputs outside the fragment, or
    consistent renamings)

    - {b Physical equality} ([v1 == v2] in [conv_val], [conv_fun],
      [conv_arguments], [Varray]): not modelled, as in Lambda/Conv.v (the two
      sides are separate heaps here).
    - {b Order of the fresh variables}: [decompose_vfun2] passes
      [k + m - 1, ..., k] in application order ([mkrel_vstack]); the model
      passes [k, ..., k + m - 1], the order of Lambda/Conv.v (a
      consistent renaming: both sides receive the same variables, levels
      are only compared for equality).
    - {b Eta on an accumulator}: [apply_whd] on [Vaccu (a, stk)] is
      [apply_stack (val_of_atom a) stk v] (vm.ml:132-184), which rebuilds
      the accumulator from its atom (re-running the code of each stuck
      match on it, rebuilding the atom [[Val_int n | acc]] of each
      projection, [val_of_proj]) before applying it; the model applies the accumulator
      word itself ([apply_varray]), as Main/ConvM.v's [machine_apply]
      does. Both give an accumulator with the same atom and the
      arguments followed by [v] (ACCUMULATE copies the fields and appends
      the arguments; re-running a match's code on an accumulator rebuilds
      an equal switch atom), in different blocks.
    - {b Eta on a partially applied fixpoint}: [apply_whd] on
      [Vfix (f, Some args)] pushes the variable and the arguments and runs
      the code of [f] in [fix_self f]; the model runs the partial
      application [w] itself ([aw_fix], [apply_varray]), whose RESTART
      pushes the same arguments: the same state after one step.
    - {b MAKEACCU fragments}: [relaccu_code n] allocates a code block for
      the level [n] on demand, outside the program; the model takes the
      position [sd_makeaccu n] of the side, which must hold [MAKEACCU n]
      ([makeaccu_at]), as it takes [sd_stop] for [stop].
      [Emit.static_code] puts the fragments of the levels
      [n < ge_makeaccu ge] at the end of the code image, at
      [Emit.makeaccu_pos] ([Popstop.makeaccu_pos_at]). A comparison that
      needs a larger level has no [conv3] derivation for this [ge]; vm.ml
      has no bound, and the theorems hold for every [ge_makeaccu].
    - {b Products}: [whd_val] reads every block of tag 0 and size other
      than 1 as a product and [dom]/[codom] read its fields 0 and 1; the
      model reads only blocks of size 2 (the only tag-0 blocks of the
      fragment: MAKEBLOCK of a product; constructors have tags from 1).
      [conv_fun] is applied to the codomain without [whd_val]; the model
      requires it to be a [VCfun] closure (in the fragment the codomain
      is the closure CLOSURE builds for the codomain's abstraction).
    - {b Universes}: the conversion problem [pb] (CONV or CUMUL) is the
      first index of [conv3], [conv_whd3], [conv_fun3] and [conv_atom3],
      passed where [vconv.ml] passes it (the codomains of products, the
      bodies of [conv_fun], sorts); everything else is compared for
      [Conv]; sorts by [sort_conv pb], and the levels of two instances by
      [sort_conv Conv] on the sorts [Type@{l}] ([inst_conv3]); the
      universe-polymorphic branch of [conv_atom] for inductive types is
      not modelled (no rule). [whd_accu] instantiates a sort atom applied
      to an instance at once ([type_atom_tag], vmvalues.ml:302-312); the
      model keeps the atom and the instance word, unchecked as in
      [uni_instance]'s [Obj.magic] ([wa_sort_inst], [A3sort_inst]), and
      decodes them where the sort is compared ([sort3]), in the same
      heap; [subst_instance_sort] reads only the levels the sort uses,
      the model decodes all of them ([dec_inst]).
    - {b Global constants}: [conv_atom]'s [Aid] case decides by the
      universe context of the constant ([table_key_instance]) whether the
      first argument is an instance; the model has both rules
      ([ca3_const]: the stacks; [ca3_const_inst]: the first argument
      decoded as an instance), without reading the context. The decoded keys of the two
      atoms are compared for equality ([equiv_id_key]); a [RelKey]
      against a [ConstKey] has no rule (vconv: [NotConvertible]).
    - {b Cofixpoints} ([Vcofix], vmvalues.ml:326-341; [conv_cofix],
      vconv.ml:214-221; [reduce_cofix], vm.ml:99-107; [mk_cofix_body],
      vmvalues.ml:594-606). [whd_val] reads an accumulator whose atom has
      tag [cofix_tag] or [cofix_evaluated_tag] as
      [Vcofix (vcf, a, args)]: [vcf] is field 0 of the atom, the closure
      of the body of the cofixpoint, in both cases (the memoised value,
      field 1 of an evaluated atom, is not read); [a] is the accumulator
      itself; [args] its fields from 3 ([W3cofix]). Two cofixpoints are
      compared by [conv_cofix3]: [check_cofix] (the same position in the
      block, the same number of cofixpoints), the types, then the bodies
      applied to a fresh cofixpoint accumulator, the siblings replaced by
      fresh variables ([mk_cofix_body3]). The deviations:
      - [current_cofix] finds the position of [vcf] among its siblings
        with OCaml's physical equality ([get_fcofix vcf pos == vcf]): the
        model compares the words ([current_cofix3]); this is not one of
        the shortcuts of {b Physical equality}, the test decides the
        result.
      - [mk_cofix_body] makes one copy [e] of the closure and overwrites
        its code pointer before each body is run; the model takes one
        copy for each body ([mcb]), with the code pointer of that body:
        the runs see the same blocks (a run does not read the code
        pointer of its own environment), but the results of the earlier
        bodies are not affected by the later writes (in OCaml they would
        be only if a result were applied again to that copy, which the
        comparison never does: it reads the results with [whd_val]).
      - Eta on a cofixpoint ([apply_whd] on [Vcofix (_, to_up, _)],
        vm.ml:176-179: [interprete (cofix_upd_code to_up)
        (cofix_upd_val to_up) (cofix_upd_env to_up) 0] with the variable
        pushed): [to_up] is the accumulator, whose code is [accumulate]:
        this is [apply_varray] of the accumulator word ([aw_cofix]).
      - {b Memoisation}. A re-entry that forces a cofixpoint overwrites
        the atom of its accumulator (SETFIELD, [Cfx_t] to [Cfxe_t]), a
        block that exists before the run. The model passes to each
        comparison the heap its values were read from, and continues the
        comparison of the siblings (the other fields, the rest of the
        stack) in the heap from before the run: there the cofixpoint is
        not evaluated yet, where the OCaml heap has the memoised value.
        [whd_val] reads both atoms as the same [Vcofix]; a later run that
        forces the cofixpoint again recomputes the value in the model,
        and reads it in OCaml. That both give convertible results is part
        of the soundness proof, not of the model.
    - {b Arrays} ([Varray], vmvalues.ml:365-369; vconv.ml:111-115).
      [whd_val] recognises an array as a block of tag 0 and size 1, the
      handle [ref (Array (a, def))] or [ref (Updated ...)] of [Parray]
      (parray.ml:82-87), and the test reads it through [Parray.length_int]
      and [Parray.fold_left2], which reroot the handle and may copy its
      elements (parray.ml:189-224). The model's handle is the abstract
      block [Block parray_tag (d :: l)] (Repr/ParrayWords.v), immutable:
      its fields are its logical value, which every [Parray] reader
      returns (persistence), so reading it does not change the heap and
      [fold_left2]'s cache, which compares the contents of the handles at
      the start even if an element comparison runs code that updates
      them, is the comparison of the fields in the heap of the arrays.
      [wv_array] reads only such a block. The other block of tag 0 and
      size 1 that VM code builds, the plain handle [[| [| blob; def |] |]]
      of a constant literal in the global data, is never a value the test
      compares: the compiler always follows it by
      [Kcamlprim (CAML_Arraycopy, lbl)] (vmbytegen.ml:811-816; "the
      array will never be an accumulator": CHECKCAMLCALL1 always calls
      [copy] on it), whose result is a handle; and a handle of a
      non-constant literal is turned into the abstract block at the
      MAKEBLOCK1 that builds it (Repr/ModelParray.v). No rule reads a
      plain block of tag 0 and size 1 (neither [wv_prod] nor
      [wv_block]): on such a word the model has no derivation, where the
      VM would read an array. Such a word may still represent an L2 block
      [Vblock 0 [v]], which no compiled term builds as a value (tag 0 is
      the tag of products, of size 2) and which Lambda/Conv.v does not
      compare either ([cw_block] asks for a positive tag). The physical equality [t1 == t2] is not
      modelled (see {b Physical equality}); neither the universe nor the
      element type is compared (there are none at runtime).
    - {b Out of the fragment} (no rule): a cofixpoint accumulator under
      a zipper ([whd_accu]'s [assert false]), primitive integers, floats,
      strings, a plain block of tag 0 and size 1 (above), the OCaml
      closure of an operation on arrays ([camlprim_tag]); a partial application
      pointed to by an [Infix_tag] pointer, and a [VCfun] closure pointed
      to by one (neither is built by compiled code). *)

From Stdlib Require Import ssreflect.
From Stdlib Require Import List ZArith.
From stdpp Require Import base list gmap relations.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From VMC.Machine Require Import Opcodes.
From VMC.Repr Require Import Model ModelCofix ModelInst ModelInt63 ModelParrayStep ParrayWords.
From VMC.Repr Require GC.
Local Open Scope Z_scope.

Abbreviation heap := (gmap blk block).

(** ** Parameters *)

(** One side of the comparison: its code, the ghost table of its array
    literals (Machine.v's [clit]), the static [accumulate] code,
    [rocq_global_data] and [rocq_atom_tbl], and vm.ml's [stop], [popstop_code n]
    and [relaccu_code n] ([sd_makeaccu n]; [None] when the side has no such
    fragment). *)
Record side := mk_side {
  sd_prog : list Z;
  sd_lit : list Z;
  sd_acc : Z;
  sd_gdp : iroots;
  sd_stop : Z;
  sd_popstop : nat → option Z;
  sd_makeaccu : nat → option Z }.

(** How [vconv.ml] reads the OCaml payloads of the atoms. *)
Record odec := mk_odec {
  dec_rel : heap → word → option nat;
  dec_const : heap → word → option kername;
  dec_ind : word → option inductive;
  dec_sort : word → option sort;
  (** a level ([Level.t], a block [[hash; data]]) *)
  dec_level : heap → word → option Level.t }.

(** [Vmvalues.uni_instance] (an [Obj.magic], vmvalues.ml:294): the levels
    of an instance word without qualities ([ModelInst.inst_words]), each
    read by the level decoder [dl]. *)
Fixpoint dec_levels (dl : heap → word → option Level.t) (h : heap) (ws : list word)
    : option (list Level.t) :=
  match ws with
  | [] => Some []
  | w :: ws =>
      match dl h w, dec_levels dl h ws with
      | Some l, Some ls => Some (l :: ls)
      | _, _ => None
      end
  end.

Definition dec_inst (dl : heap → word → option Level.t) (h : heap) (w : word)
    : option (list Level.t) :=
  match inst_words h w with
  | Some (_, ws) => dec_levels dl h ws
  | None => None
  end.

(** ** Code and closures *)

(** [Is_instruction(c, op)]. *)
Definition is_op (prog : list Z) (c : Z) (op : opcode) : bool :=
  bool_decide (operand prog c = Some (Z.of_nat (opcode_number op))).

(** [rocq_is_accumulate_code] (rocq_values.c:38-44). *)
Definition is_accumulate (prog : list Z) (c : Z) : bool := is_op prog c ACCUMULATE.

(** [Vmvalues.vm_closure_kind] and [rocq_kind_of_closure]
    (rocq_values.c:27-36). *)
Inductive closure_kind := VCfun | VCfix | VCfix_partial | VCaccu.

Definition kind_of_closure (prog : list Z) (c : Z) : closure_kind :=
  if is_op prog c GRAB then VCfun
  else
    let is_app := is_op prog c RESTART in
    let c' := if is_app then c + 1 else c in
    if is_op prog c' GRABREC then (if is_app then VCfix_partial else VCfix)
    else if is_op prog c' MAKEACCU then VCaccu
    else VCfun.

(** [rocq_closure_arity] (rocq_values.c:48-60) of a closure whose code is
    [c] and whose block has [wosize] fields; [None] is [caml_failwith]. *)
Definition closure_arity (prog : list Z) (c : Z) (wosize : nat) : option Z :=
  if is_op prog c RESTART then
    if is_op prog (c + 1) GRAB then
      match operand prog (c + 2) with
      | Some n => Some (4 + n - Z.of_nat wosize)
      | None => None
      end
    else if (wosize =? 3)%nat then Some 1 else None
  else if is_op prog c GRAB then
    match operand prog (c + 1) with
    | Some n => Some (1 + n)
    | None => None
    end
  else Some 1.

(** [Code_val] of a closure, and its number of fields. *)
Definition closure_of (h : heap) (w : word) : option (Z * nat) :=
  match w with
  | WPtr b =>
      match h !! b with
      | Some (Block t (WCode c :: fs)) => if bool_decide (t = Closure_tag) then Some (c, S (length fs)) else None
      | _ => None
      end
  | _ => None
  end.

(** [Code_val] of a closure or of a function of a block of mutually
    recursive closures ([fun_code], [fix_code]: the field the pointer
    points to, [Model.closure_code]). *)
Definition code_of (h : heap) (w : word) : option Z :=
  match w with
  | WPtr b =>
      match h !! b with
      | Some (Block t (WCode c :: _)) => if bool_decide (t = Closure_tag) then Some c else None
      | _ => None
      end
  | WInfix b k =>
      match h !! b with
      | Some (Block t fs) =>
          if bool_decide (t = Closure_tag ∧ 0 < k) then
            match fs !! Z.to_nat k with Some (WCode c) => Some c | _ => None end
          else None
      | None => None
      end
  | _ => None
  end.

Definition closure_arity3 (S : side) (h : heap) (w : word) : option Z :=
  match closure_of h w with
  | Some (c, sz) => closure_arity (sd_prog S) c sz
  | None => None
  end.

(** ** Weak head normal forms ([Vmvalues.whd_val], [whd_accu]) *)

(** The atoms of the fragment, with their payload word. *)
Inductive atom3 :=
| A3id (p : word)      (** [Aid key], tag 0 *)
| A3ind (p : word)     (** [Aind ind], tag 1 *)
| A3sort (p : word)    (** [Asort s], tag 2 *)
| A3sort_inst (p a : word)
    (** [Asort (subst_instance_sort u s)]: the sort atom of payload [p]
        applied to the instance word [a] *)
| A3rel (n : Z).       (** [Aid (RelKey n)] of a closure whose code is [MAKEACCU n] ([VCaccu]) *)

(** Zippers: the arguments of an accumulator (its fields from 3), and the
    [vswitch] record of a switch atom. *)
Inductive zip3 :=
| Z3app (args : list word)
| Z3switch (sw : word)
| Z3fix (f : word) (args : list word)  (** [Zfix (f, args)]: a fixpoint stuck on its recursive argument *)
| Z3proj (n : Z).  (** [Zproj n]: the projection of index [n] *)

Inductive whd3 :=
| W3prod (dom codom : word)
| W3fun (f : word)
| W3const (n : Z)
| W3block (tag : Z) (fs : list word)
| W3accu (w : word) (a : atom3) (stk : list zip3)
| W3fix (w : word) (f : word) (args : option (list word))
    (** [Vfix (f, None)] ([w = f]) or [Vfix (f, Some w)], [args] the fields of [w] from 3 *)
| W3cofix (w : word) (cf : word) (args : option (list word))
    (** [Vcofix (cf, w, args)]: [w] is the accumulator, [cf] the closure of
        the body (field 0 of its atom), [args] the fields of [w] from 3
        ([None] when there is none) *)
| W3array (es : list word) (d : word).
    (** [Varray t]: the elements and the default of the handle [t] *)

(** [Zapp] of the fields from 3 of an accumulator, as [whd_accu] reads
    them for a cofixpoint: [None] for a block of size 3. *)
Definition cofix_args (args : list word) : option (list word) :=
  match args with [] => None | _ :: _ => Some args end.

Definition push_args (args : list word) (stk : list zip3) : list zip3 :=
  match args with [] => stk | _ :: _ => Z3app args :: stk end.

(** OCaml tags [whd_val] reads as an ordinary block ([Vblock]): not 0 (a
    product or an array), not [Closure_tag] / [Infix_tag] (closures),
    [String_tag], [Double_tag], [Custom_tag] (primitive values), and an
    OCaml tag: not the pseudo-tags of an array handle and of the OCaml
    closure of an operation on arrays (Repr/ParrayWords.v). *)
Definition plain_tag (t : Z) : Prop :=
  t ≠ 0 ∧ t ≠ Closure_tag ∧ t ≠ 249 ∧ t ≠ 252 ∧ t ≠ 253 ∧ t ≠ 255 ∧ t < parray_tag.

(** [whd_accu a stk] (vmvalues.ml:296-345) on the accumulator word [a]:
    its atom (field 2) and the stack, innermost zipper first. *)
Inductive whd_accu3 (h : heap) : word → list zip3 → atom3 → list zip3 → Prop :=
| wa_id b f0 f1 ba args stk p :
    h !! b = Some (Block Closure_tag (f0 :: f1 :: WPtr ba :: args)) →
    h !! ba = Some (Block 0 [p]) →
    whd_accu3 h (WPtr b) stk (A3id p) (push_args args stk)
| wa_ind b f0 f1 ba args stk p :
    h !! b = Some (Block Closure_tag (f0 :: f1 :: WPtr ba :: args)) →
    h !! ba = Some (Block 1 [p]) →
    whd_accu3 h (WPtr b) stk (A3ind p) (push_args args stk)
| wa_sort b f0 f1 ba args stk p :
    h !! b = Some (Block Closure_tag (f0 :: f1 :: WPtr ba :: args)) →
    h !! ba = Some (Block 2 [p]) → push_args args stk = [] →
    whd_accu3 h (WPtr b) stk (A3sort p) []
(** A sort atom whose only zipper is one instance (vmvalues.ml:305-310). *)
| wa_sort_inst b f0 f1 ba args stk p a :
    h !! b = Some (Block Closure_tag (f0 :: f1 :: WPtr ba :: args)) →
    h !! ba = Some (Block 2 [p]) → push_args args stk = [Z3app [a]] →
    whd_accu3 h (WPtr b) stk (A3sort_inst p a) []
| wa_switch b f0 f1 ba args stk a' z a0 stk' :
    h !! b = Some (Block Closure_tag (f0 :: f1 :: WPtr ba :: args)) →
    h !! ba = Some (Block 5 [a'; z]) →
    whd_accu3 h a' (Z3switch z :: push_args args stk) a0 stk' →
    whd_accu3 h (WPtr b) stk a0 stk'
(** [fix_app_tag] (vmvalues.ml:318-322): the atom [[| acc; fa |]] of a
    fixpoint stuck on its recursive argument [acc]; [fa] is the closure
    GRABREC built, whose field 2 is the fixpoint and whose fields from 3
    are the arguments before the recursive one. *)
| wa_fix b f0 f1 ba args stk a' bf fc fi f fargs a0 stk' :
    h !! b = Some (Block Closure_tag (f0 :: f1 :: WPtr ba :: args)) →
    h !! ba = Some (Block 4 [a'; WPtr bf]) →
    h !! bf = Some (Block Closure_tag (fc :: fi :: f :: fargs)) →
    whd_accu3 h a' (Z3fix f fargs :: push_args args stk) a0 stk' →
    whd_accu3 h (WPtr b) stk a0 stk'
(** [proj_tag] (vmvalues.ml:315-317): the atom [[| Val_int n; acc |]] of a
    projection stuck on the accumulator [acc], built by PROJ. *)
| wa_proj b f0 f1 ba args stk n a' a0 stk' :
    h !! b = Some (Block Closure_tag (f0 :: f1 :: WPtr ba :: args)) →
    h !! ba = Some (Block 3 [WInt n; a']) →
    whd_accu3 h a' (Z3proj n :: push_args args stk) a0 stk' →
    whd_accu3 h (WPtr b) stk a0 stk'.

(** [whd_val] (vmvalues.ml:361-385). *)
Inductive whd_val3 (S : side) (h : heap) : word → whd3 → Prop :=
| wv_int n : whd_val3 S h (WInt n) (W3const n)
| wv_atom t : plain_tag t → whd_val3 S h (WAtom t) (W3block t [])
| wv_prod b d c : h !! b = Some (Block 0 [d; c]) → whd_val3 S h (WPtr b) (W3prod d c)
| wv_block b t fs :
    h !! b = Some (Block t fs) → plain_tag t → whd_val3 S h (WPtr b) (W3block t fs)
| wv_fun b c fs :
    h !! b = Some (Block Closure_tag (WCode c :: fs)) →
    is_accumulate (sd_prog S) c = false → kind_of_closure (sd_prog S) c = VCfun →
    whd_val3 S h (WPtr b) (W3fun (WPtr b))
| wv_accu b c fs a stk :
    h !! b = Some (Block Closure_tag (WCode c :: fs)) →
    is_accumulate (sd_prog S) c = true → whd_accu3 h (WPtr b) [] a stk →
    whd_val3 S h (WPtr b) (W3accu (WPtr b) a stk)
(** A function of a block of fixpoints ([VCfix]: its code is GRABREC),
    pointed to by a [Closure_tag] or an [Infix_tag] pointer. *)
| wv_fix w c :
    code_of h w = Some c → kind_of_closure (sd_prog S) c = VCfix →
    whd_val3 S h w (W3fix w w None)
(** Its partial application ([VCfix_partial], the closure GRABREC
    builds): the fixpoint is field 2, the arguments the fields from 3. *)
| wv_fix_partial b c f1 f args :
    h !! b = Some (Block Closure_tag (WCode c :: f1 :: f :: args)) →
    kind_of_closure (sd_prog S) c = VCfix_partial →
    whd_val3 S h (WPtr b) (W3fix (WPtr b) f (Some args))
(** A function of [mk_fix_body]'s copy ([VCaccu]: its code is
    [MAKEACCU n]), read as [Aid (RelKey n)] ([int_tcode (fun_code o) 1]). *)
| wv_relaccu w c n :
    code_of h w = Some c → kind_of_closure (sd_prog S) c = VCaccu →
    operand (sd_prog S) (c + 1) = Some n →
    whd_val3 S h w (W3accu w (A3rel n) [])
(** The accumulator of a cofixpoint ([whd_accu], vmvalues.ml:326-341):
    its atom has tag [cofix_tag] (6) or [cofix_evaluated_tag] (7) and
    [cf], the closure of the body, as field 0. *)
| wv_cofix b c f1 ba args t cf fa :
    h !! b = Some (Block Closure_tag (WCode c :: f1 :: WPtr ba :: args)) →
    is_accumulate (sd_prog S) c = true →
    h !! ba = Some (Block t (cf :: fa)) → t = Atom_cofix_tag ∨ t = Atom_cofixevaluated_tag →
    whd_val3 S h (WPtr b) (W3cofix (WPtr b) cf (cofix_args args))
(** An array handle: its logical value, which [Parray.length_int] and
    [Parray.fold_left2] read (see {b Arrays} in the header). *)
| wv_array b d l :
    h !! b = Some (Block parray_tag (d :: l)) → whd_val3 S h (WPtr b) (W3array l d).

(** The closure [cf] of the body of a cofixpoint ([vcofix]): its fields
    [fs] ([code | Val_int 2 | a_0 .. a_(n-1) | free variables | types],
    CLOSURECOFIX, rocq_interp.c:916-972), the code pointers [tcs] of its
    type vector (the last field, [cofix_types]: its size is the number
    [n] of cofixpoints of the block), and the closures [cfs] of the
    bodies of the [n] cofixpoints ([get_fcofix cf j], vmvalues.ml:575-578:
    [whd_val] of the accumulator [a_j], field [j + 2]). *)
Inductive read_cofix (S : side) (h : heap) (cf : word) : list word → list Z → list word → Prop :=
| rcofix b fs tv tcs cfs :
    cf = WPtr b → h !! b = Some (Block Closure_tag fs) →
    last fs = Some (WPtr tv) → h !! tv = Some (Block Abstract_tag (WCode <$> tcs)) →
    length cfs = length tcs →
    (∀ j cfj, cfs !! j = Some cfj →
       ∃ a w o, fs !! (j + 2)%nat = Some a ∧ whd_val3 S h a (W3cofix w cfj o)) →
    read_cofix S h cf fs tcs cfs.

(** [current_cofix vcf] (vmvalues.ml:580-588): the first position whose
    cofixpoint has the body [cf]. *)
Definition current_cofix3 (cf : word) (cfs : list word) (i : nat) : Prop :=
  cfs !! i = Some cf ∧ ∀ j, (j < i)%nat → cfs !! j ≠ Some cf.

Definition is_fun3 (d : whd3) : bool := if d is W3fun _ then true else false.

(** [Vmvalues.compare_zipper]/[compare_stack] (vconv.ml:39-52). *)
Definition compare_zip3 (z1 z2 : zip3) : bool :=
  match z1, z2 with
  | Z3app a1, Z3app a2 => (length a1 =? length a2)%nat
  | Z3switch _, Z3switch _ => true
  | Z3fix _ a1, Z3fix _ a2 => (length a1 =? length a2)%nat
  | Z3proj _, Z3proj _ => true
  | _, _ => false
  end.

Fixpoint compare_stack3 (s1 s2 : list zip3) : bool :=
  match s1, s2 with
  | [], [] => true
  | z1 :: s1, z2 :: s2 => compare_zip3 z1 z2 && compare_stack3 s1 s2
  | _, _ => false
  end.

(** ** Switch records and annotations *)

(** The fields of a block, or of a static atom ([Wosize] 0). *)
Inductive block_fields (h : heap) : word → list word → Prop :=
| bf_atom t : block_fields h (WAtom t) []
| bf_block b t fs : h !! b = Some (Block t fs) → block_fields h (WPtr b) fs.

(** A bytecode wrapper ([tcode]: [Abstract_tag | code]). *)
Definition code_wrapper (h : heap) (w : word) (c : Z) : Prop :=
  ∃ b, w = WPtr b ∧ h !! b = Some (Block Abstract_tag [WCode c]).

(** [Vmvalues.vswitch] (vmvalues.ml:195-201), the zipper of a switch atom
    as MAKESWITCHBLOCK builds it. *)
Record vswitch3 := mk_vswitch3 {
  s3_type_code : Z;
  s3_code : Z;
  s3_annot : word;
  s3_stk : list word;
  s3_env : word }.

Inductive read_switch (h : heap) : word → vswitch3 → Prop :=
| rsw bz wt wc tc c an sv env stk :
    h !! bz = Some (Block 0 [wt; wc; an; sv; env]) →
    code_wrapper h wt tc → code_wrapper h wc c → block_fields h sv stk →
    read_switch h (WPtr bz) (mk_vswitch3 tc c an stk env).

(** The [rtbl] of an annotation ([annot_switch] record: [rtbl], [tailcall],
    [max_stack_size]): an array of pairs [(tag, arity)]. *)
Inductive read_pairs (h : heap) : list word → list (Z * Z) → Prop :=
| rp_nil : read_pairs h [] []
| rp_cons bp t a ws ps :
    h !! bp = Some (Block 0 [WInt t; WInt a]) → read_pairs h ws ps →
    read_pairs h (WPtr bp :: ws) ((t, a) :: ps).

(** [sw_annot.rtbl] and [sw_annot.tailcall] (an OCaml [bool]). *)
Inductive read_annot (h : heap) : word → list (Z * Z) → bool → Prop :=
| ran ba wr tcw mss ws rt tc :
    h !! ba = Some (Block 0 [wr; tcw; mss]) → block_fields h wr ws → read_pairs h ws rt →
    tcw = WInt (if tc then 1 else 0) →
    read_annot h (WPtr ba) rt tc.

(** ** Fresh variables and re-entry states *)

(** The re-entries and the comparison are parametrized by the relation
    [run] that the runs of the re-entries satisfy: [run3] for the
    comparison of the VM (the abbreviations without [_with] below). *)
Section Run.
Context (run : side → state → heap → word → Prop).

Section Reentry.
Context (D : odec) (Sd : side).

(** [val_of_rel n]: [Closure_tag | accumulate | Val_int 2 | Aid (RelKey n)].
    The payload [p] (OCaml's [RelKey n]) is an immediate or a block of the
    heap that is not a closure, as the foreign values of the L2 → L3
    relation ([Refine/Repr.v], [fgn_ok]: [Is_accu] of GRABREC reads its
    tag). *)
Definition rel_payload_ok (h : heap) (p : word) : Prop :=
  match p with
  | WPtr bp => ∃ bl, h !! bp = Some bl ∧ bl.(blk_tag) ≠ Closure_tag
  | WInfix _ _ => False
  | _ => True
  end.

Definition rel_accu (h : heap) (n : nat) (w : word) : Prop :=
  ∃ b ba p, w = WPtr b ∧
    h !! b = Some (Block Closure_tag [WCode (sd_acc Sd); WInt 2; WPtr ba]) ∧
    h !! ba = Some (Block 0 [p]) ∧ dec_rel D h p = Some n ∧ rel_payload_ok h p.

(** [ws] are the fresh variables of levels [k], [k + 1], ... *)
Fixpoint fresh_ok (h : heap) (k : nat) (ws : list word) : Prop :=
  match ws with
  | [] => True
  | w :: ws => rel_accu h k w ∧ fresh_ok h (S k) ws
  end.

(** The frame [push_ra ra] pushes. *)
Definition ra_words (ra : Z) : list word := [WRet ra; WInt 0; WInt 0].

(** [apply_varray vf args] (vm.ml:57-67): [c] is [fun_code vf]. *)
Definition apply_st (c : Z) (vf : word) (args : list word) (h : heap) : state :=
  St c (args ++ ra_words (sd_stop Sd)) vf vf (Z.of_nat (length args) - 1) h.

(** [type_of_switch sw] (vm.ml:109-113). *)
Definition type_st (sw : vswitch3) (h : heap) : state :=
  St (s3_type_code sw) (s3_stk sw) (WInt 0) (s3_env sw) 0 h.

(** [apply_switch sw arg] (vm.ml:115-122), for a tail switch [tc] or with
    [popstop_code #|sw_stk|] at [ps]. *)
Definition branch_st (sw : vswitch3) (tc : bool) (ps : Z) (arg : word) (h : heap) : state :=
  if tc then St (s3_code sw) (s3_stk sw ++ ra_words (sd_stop Sd)) arg (s3_env sw) 0 h
  else St (s3_code sw) (ra_words ps ++ s3_stk sw) arg (s3_env sw) 0 h.

(** [interprete] from [σ0] returns [r]; [h1] is the heap at STOP. The
    machine is the one of the C loop, with primitive arrays
    ([vm_step_pa], Repr/ModelParrayStep.v): a re-entry may build and force
    cofixpoints, compute on integers and on arrays. *)
Definition run3 (σ0 : state) (h1 : heap) (r : word) : Prop :=
  ∃ σ1, rtc (vm_step_pa (sd_prog Sd) (sd_lit Sd) (sd_acc Sd) (sd_gdp Sd)) σ0 σ1 ∧
    final (sd_prog Sd) σ1 r ∧ st_heap σ1 = h1.

(** [vf] applied to the [m > 0] fresh variables [k .. k + m - 1]. *)
Inductive apply_fresh3_with (h : heap) (vf : word) (k m : nat) : heap → word → Prop :=
| af h0 ws c h1 r :
    h ⊆ h0 → GC.heap_ptrs h0 → fresh_ok h0 k ws → length ws = m → (0 < m)%nat →
    code_of h0 vf = Some c → run Sd (apply_st c vf ws h0) h1 r →
    apply_fresh3_with h vf k m h1 r.

(** [apply_whd k whd] (vm.ml:162-184) on a function or an accumulator
    (see the deviation on accumulators above). *)
Inductive apply_whd3_with (h : heap) (k : nat) : whd3 → heap → word → Prop :=
| aw_fun f h1 r : apply_fresh3_with h f k 1 h1 r → apply_whd3_with h k (W3fun f) h1 r
| aw_accu w a stk h1 r : apply_fresh3_with h w k 1 h1 r → apply_whd3_with h k (W3accu w a stk) h1 r
(** On a fixpoint ([apply_whd] on [Vfix]): for [Vfix (f, None)] vm.ml
    pushes the variable and runs [fix_code f] in [fix_self f], which is
    [apply_varray]'s state; for [Vfix (f, Some args)] it pushes the
    variable and the arguments and runs the code of [f], the model runs
    the partial application itself (the RESTART before the code of [f]
    pushes the same arguments: the same state after one step). *)
| aw_fix w f o h1 r : apply_fresh3_with h w k 1 h1 r → apply_whd3_with h k (W3fix w f o) h1 r
(** On a cofixpoint ([apply_whd] on [Vcofix (_, to_up, _)], vm.ml:176-179):
    the accumulator [to_up] is run on the variable, in itself as
    environment: [apply_varray] of the accumulator word. *)
| aw_cofix w cf o h1 r : apply_fresh3_with h w k 1 h1 r → apply_whd3_with h k (W3cofix w cf o) h1 r.

Definition type_of_switch3_with (h : heap) (sw : vswitch3) (h1 : heap) (r : word) : Prop :=
  run Sd (type_st sw h) h1 r.

(** [branch_arg k (tag, arity)] (vmvalues.ml:621-633), allocated in a
    heap extending [h]. *)
Inductive branch_arg3 (h : heap) (k : nat) (tag ar : Z) : heap → word → Prop :=
| ba_const : ar = 0 → branch_arg3 h k tag ar h (WInt tag)
| ba_block h0 ws b :
    0 < ar → tag < 245 → h ⊆ h0 → GC.heap_ptrs h0 → fresh_ok h0 k ws → length ws = Z.to_nat ar → h0 !! b = None →
    branch_arg3 h k tag ar (<[b := Block tag ws]> h0) (WPtr b)
| ba_ext h0 ws b :
    0 < ar → 245 ≤ tag → h ⊆ h0 → GC.heap_ptrs h0 → fresh_ok h0 k ws → length ws = Z.to_nat ar → h0 !! b = None →
    branch_arg3 h k tag ar (<[b := Block 245 (WInt (tag - 245) :: ws)]> h0) (WPtr b).

Inductive apply_switch3_with (h : heap) (sw : vswitch3) (tc : bool) (arg : word) : heap → word → Prop :=
| as_tail h1 r : tc = true → run Sd (branch_st sw true 0 arg h) h1 r → apply_switch3_with h sw tc arg h1 r
| as_pop ps h1 r :
    tc = false → sd_popstop Sd (length (s3_stk sw)) = Some ps →
    run Sd (branch_st sw false ps arg h) h1 r → apply_switch3_with h sw tc arg h1 r.

(** ** Blocks of fixpoints ([Vm.reduce_fix], vm.ml:89-97) *)

(** [Vm.reduce_fix k vf]: the types of the block ([fix_types fb]) are run
    by [interprete c crazy_val (fix_env fb) 0], with an empty stack. *)
Definition fixtype_st (tc : Z) (et : word) (h : heap) : state := St tc [] (WInt 0) et 0 h.

(** [rocq_set_bytecode_field e (3 j) (relaccu_code (k + j))] for each
    function [j] of [mk_fix_body]'s copy [e = Obj.dup fb]
    (vmvalues.ml:558-563). *)
Fixpoint set_codes (j : nat) (ps : list Z) (fs : list word) : list word :=
  match ps with
  | [] => fs
  | p :: ps => set_codes (S j) ps (<[(3 * j)%nat := WCode p]> fs)
  end.

(** [relaccu_code n] (vmvalues.ml:545-556): a code fragment [MAKEACCU n]
    ([rocq_makeaccu], rocq_fix_code.c:68-77), which vm.ml allocates on
    demand outside the program: the model takes the position
    [sd_makeaccu n] of the side, which must hold it. The code image has
    one for each level [n < ge_makeaccu ge], at [Emit.makeaccu_pos]
    ([Popstop.makeaccu_pos_at]). *)
Definition makeaccu_at (p : Z) (n : nat) : Prop :=
  sd_makeaccu Sd n = Some p ∧ is_op (sd_prog Sd) p MAKEACCU = true ∧ operand (sd_prog Sd) (p + 1) = Some (Z.of_nat n).

(** [mk_fix_body k ndef fb] (vmvalues.ml:558-569) on the block of fields
    [fs] whose functions have the code pointers [cs] and whose info word
    is [inf]: a copy of the block (in a heap extending [h]) whose code
    pointers are [MAKEACCU (k + j)] fragments, and for each function [j]
    the closure [[cs_j + 2 | Val_int 2 | fix_env e]] (the RESTART after
    GRABREC, over the last function of the copy). *)
Inductive mk_fix_body3 (h : heap) (k : nat) (fs : list word) (cs : list Z) (inf : Z) :
    heap → list word → Prop :=
| mfb h0 ps b' bs :
    h ⊆ h0 → GC.heap_ptrs h0 → length ps = length cs → (∀ j p, ps !! j = Some p → makeaccu_at p (k + j)) →
    h0 !! b' = Some (Block Closure_tag (set_codes 0 ps fs)) →
    length bs = length cs →
    (∀ j c w, cs !! j = Some c → bs !! j = Some w → ∃ bj, w = WPtr bj ∧
       h0 !! bj = Some (Block Closure_tag [WCode (c + 2); WInt 2; ptr_word b' (inf - 2)])) →
    mk_fix_body3 h k fs cs inf h0 bs.

(** ** Blocks of cofixpoints ([Vm.reduce_cofix], vm.ml:99-107) *)

(** [Vm.reduce_cofix k vcf] runs the types of the block ([cofix_types])
    by [interprete c crazy_val (cofix_env vcf) 0]: [fixtype_st] with the
    closure of the body as environment. *)

(** One body of [mk_cofix_body apply_varray k ndef vcf]
    (vmvalues.ml:594-606), for the closure [vcf] of fields [fs] and the
    cofixpoint whose body has the code [c] ([fun_code (get_fcofix vcf i)]):
    in a heap [h0] extending [h], with three new blocks (not blocks of
    [h]: [Obj.dup] and [Obj.new_block] allocate):
    - [be] is the copy [e = Obj.dup vcf] whose fields [2 .. ndef + 1]
      (the accumulators of the cofixpoints of the block) are the fresh
      variables [k .. k + ndef - 1] ([val_of_rel]) and whose code pointer
      is [c] ([set_bytecode_field e 0 (fun_code vcfi)]);
    - [bat] is the atom [Obj.new_block cofix_tag 1], whose field is
      [Val_unit];
    - [bs] is the accumulator [obj_of_atom atom]
      ([accumulate | Val_int 2 | atom]);
    and the body is [apply_varray e [|self|]]: run from [apply_st]. *)
Inductive mk_cofix_body3_with (h : heap) (k : nat) (fs : list word) (ndef : nat) (c : Z) :
    heap → word → Prop :=
| mcb h0 rels be bat bs h1 r :
    h ⊆ h0 → GC.heap_ptrs h0 → h !! be = None → h !! bat = None → h !! bs = None → be ≠ bs →
    fresh_ok h0 k rels → length rels = ndef →
    h0 !! be = Some (Block Closure_tag (WCode c :: take 1 (drop 1 fs) ++ rels ++ drop (2 + ndef) fs)) →
    h0 !! bat = Some (Block Atom_cofix_tag [WInt 0]) →
    h0 !! bs = Some (Block Closure_tag [WCode (sd_acc Sd); WInt 2; WPtr bat]) →
    run Sd (apply_st c (WPtr be) [WPtr bs] h0) h1 r →
    mk_cofix_body3_with h k fs ndef c h1 r.

End Reentry.

(** [current_fix] and [first_fix] (rocq_values.c:64-71): a pointer to the
    function [i] of the block [b] ([Infix_offset_val / 3]). *)
Inductive fix_ptr : word → blk → nat → Prop :=
| fp_first b : fix_ptr (WPtr b) b 0
| fp_infix b k : 0 < k → fix_ptr (WInfix b k) b (Z.to_nat (k / 3)).

(** The block of the fixpoint [f]: its fields [fs], the code pointers [cs]
    of its functions (fields [3 j]), the code pointers [tcs] of its type
    vector (the last field, [fix_types]: its size is the number of
    functions), and the info word [inf] of its first function
    ([Field(fb, 1)], which [rocq_last_fix] reads). *)
Inductive read_fix (h : heap) (f : word) : blk → nat → list word → list Z → list Z → Z → Prop :=
| rfix b i fs tv tcs cs inf :
    fix_ptr f b i → h !! b = Some (Block Closure_tag fs) →
    last fs = Some (WPtr tv) → h !! tv = Some (Block Abstract_tag (WCode <$> tcs)) →
    fs !! 1%nat = Some (WInt inf) →
    length cs = length tcs → (∀ j c, cs !! j = Some c → fs !! (3 * j)%nat = Some (WCode c)) →
    read_fix h f b i fs cs tcs inf.

(** The level of a variable atom: the decoded [RelKey n] of its payload, or
    the operand of a MAKEACCU closure. *)
Inductive id_level3 (D : odec) (h : heap) : atom3 → nat → Prop :=
| il_key p n : dec_rel D h p = Some n → id_level3 D h (A3id p) n
| il_rel n : id_level3 D h (A3rel (Z.of_nat n)) n.

(** The sort of a sort atom: its decoded payload, instantiated by the
    decoded instance for [A3sort_inst] ([UVars.subst_instance_sort]). *)
Inductive sort3 (D : odec) (h : heap) : atom3 → sort → Prop :=
| so3_sort p s : dec_sort D p = Some s → sort3 D h (A3sort p) s
| so3_inst p a s ls :
    dec_sort D p = Some s → dec_inst (dec_level D) h a = Some ls →
    sort3 D h (A3sort_inst p a) (subst_instance (Instance.of_level_instance ls) s).

(** ** The comparison *)

Section Conv3.
Context (sort_conv : conv_pb → sort → sort → Prop) (D : odec) (S1 S2 : side).

(** [Conversion.convert_instances ~flex:false]: equal levels, compared
    one by one as the sorts [Type@{l}]. *)
Definition inst_conv3 (ls1 ls2 : list Level.t) : Prop :=
  Forall2 (λ l1 l2, sort_conv Conv (sType (Universe.of_level l1)) (sType (Universe.of_level l2))) ls1 ls2.

Inductive conv3_with : conv_pb → nat → heap → word → heap → word → Prop :=
| c3_whd pb k h1 w1 h2 w2 d1 d2 :
    whd_val3 S1 h1 w1 d1 → whd_val3 S2 h2 w2 d2 → conv_whd3_with pb k h1 d1 h2 d2 →
    conv3_with pb k h1 w1 h2 w2

with conv_whd3_with : conv_pb → nat → heap → whd3 → heap → whd3 → Prop :=
| cw3_prod pb k h1 d1 c1 h2 d2 c2 :
    conv3_with Conv k h1 d1 h2 d2 → conv_fun3_with pb k h1 c1 h2 c2 →
    conv_whd3_with pb k h1 (W3prod d1 c1) h2 (W3prod d2 c2)
| cw3_fun pb k h1 f1 h2 f2 :
    conv_fun3_with Conv k h1 f1 h2 f2 → conv_whd3_with pb k h1 (W3fun f1) h2 (W3fun f2)
| cw3_const pb k h1 h2 n :
    conv_whd3_with pb k h1 (W3const n) h2 (W3const n)
| cw3_block pb k h1 h2 tag fs1 fs2 :
    conv_args3_with k h1 fs1 h2 fs2 → conv_whd3_with pb k h1 (W3block tag fs1) h2 (W3block tag fs2)
| cw3_accu pb k h1 w1 a1 s1 h2 w2 a2 s2 :
    conv_atom3_with pb k h1 a1 s1 h2 a2 s2 → conv_whd3_with pb k h1 (W3accu w1 a1 s1) h2 (W3accu w2 a2 s2)
| cw3_eta pb k h1 d1 h2 d2 h1' r1 h2' r2 :
    xorb (is_fun3 d1) (is_fun3 d2) = true →
    apply_whd3_with D S1 h1 k d1 h1' r1 → apply_whd3_with D S2 h2 k d2 h2' r2 →
    conv3_with Conv (S k) h1' r1 h2' r2 → conv_whd3_with pb k h1 d1 h2 d2
(** Two fixpoints, unapplied or applied to as many arguments (vconv.ml:88-92). *)
| cw3_fix pb k h1 w1 f1 h2 w2 f2 :
    conv_fix3_with k h1 f1 h2 f2 → conv_whd3_with pb k h1 (W3fix w1 f1 None) h2 (W3fix w2 f2 None)
| cw3_fix_app pb k h1 w1 f1 a1 h2 w2 f2 a2 :
    length a1 = length a2 → conv_fix3_with k h1 f1 h2 f2 → conv_args3_with k h1 a1 h2 a2 →
    conv_whd3_with pb k h1 (W3fix w1 f1 (Some a1)) h2 (W3fix w2 f2 (Some a2))
(** Two cofixpoints, unapplied or applied to as many arguments
    (vconv.ml:87-90). *)
| cw3_cofix pb k h1 w1 cf1 h2 w2 cf2 :
    conv_cofix3_with k h1 cf1 h2 cf2 →
    conv_whd3_with pb k h1 (W3cofix w1 cf1 None) h2 (W3cofix w2 cf2 None)
| cw3_cofix_app pb k h1 w1 cf1 a1 h2 w2 cf2 a2 :
    length a1 = length a2 → conv_cofix3_with k h1 cf1 h2 cf2 → conv_args3_with k h1 a1 h2 a2 →
    conv_whd3_with pb k h1 (W3cofix w1 cf1 (Some a1)) h2 (W3cofix w2 cf2 (Some a2))
(** Two arrays (vconv.ml:111-115): the same length, the elements pairwise,
    then the defaults, all for [Conv] and in the heap of the arrays. *)
| cw3_array pb k h1 es1 d1 h2 es2 d2 :
    length es1 = length es2 → conv_args3_with k h1 es1 h2 es2 → conv3_with Conv k h1 d1 h2 d2 →
    conv_whd3_with pb k h1 (W3array es1 d1) h2 (W3array es2 d2)

(** [conv_fun] with [decompose_vfun2]. *)
with conv_fun3_with : conv_pb → nat → heap → word → heap → word → Prop :=
| cf3 pb k h1 f1 h2 f2 a1 a2 h1' r1 h2' r2 :
    whd_val3 S1 h1 f1 (W3fun f1) → whd_val3 S2 h2 f2 (W3fun f2) →
    closure_arity3 S1 h1 f1 = Some a1 → closure_arity3 S2 h2 f2 = Some a2 →
    0 < Z.min a1 a2 →
    apply_fresh3_with D S1 h1 f1 k (Z.to_nat (Z.min a1 a2)) h1' r1 →
    apply_fresh3_with D S2 h2 f2 k (Z.to_nat (Z.min a1 a2)) h2' r2 →
    conv3_with pb (k + Z.to_nat (Z.min a1 a2)) h1' r1 h2' r2 →
    conv_fun3_with pb k h1 f1 h2 f2

with conv_atom3_with : conv_pb → nat → heap → atom3 → list zip3 → heap → atom3 → list zip3 → Prop :=
| ca3_ind pb k h1 p1 s1 h2 p2 s2 ind :
    dec_ind D p1 = Some ind → dec_ind D p2 = Some ind →
    compare_stack3 s1 s2 = true → conv_stack3_with k h1 s1 h2 s2 →
    conv_atom3_with pb k h1 (A3ind p1) s1 h2 (A3ind p2) s2
| ca3_rel pb k h1 a1 s1 h2 a2 s2 n :
    id_level3 D h1 a1 n → id_level3 D h2 a2 n →
    compare_stack3 s1 s2 = true → conv_stack3_with k h1 s1 h2 s2 →
    conv_atom3_with pb k h1 a1 s1 h2 a2 s2
(** Two global constants ([Aid (ConstKey kn)], vconv.ml:153-156): the same
    constant, the same stack shape, then the stacks. *)
| ca3_const pb k h1 p1 s1 h2 p2 s2 kn :
    dec_const D h1 p1 = Some kn → dec_const D h2 p2 = Some kn →
    compare_stack3 s1 s2 = true → conv_stack3_with k h1 s1 h2 s2 →
    conv_atom3_with pb k h1 (A3id p1) s1 h2 (A3id p2) s2
| ca3_sort pb k h1 p1 s1 h2 p2 s2 so1 so2 :
    dec_sort D p1 = Some so1 → dec_sort D p2 = Some so2 → sort_conv pb so1 so2 →
    conv_atom3_with pb k h1 (A3sort p1) s1 h2 (A3sort p2) s2
(** Sorts, each possibly applied to an instance ([ca3_sort] is the case
    without instances). *)
| ca3_sort_inst pb k h1 a1 s1 h2 a2 s2 so1 so2 :
    sort3 D h1 a1 so1 → sort3 D h2 a2 so2 → sort_conv pb so1 so2 →
    conv_atom3_with pb k h1 a1 s1 h2 a2 s2
(** Two universe-polymorphic constants (vconv.ml:157-166): the same
    constant, the same stack shape, the instances (argument 0) equal, then
    the rest of the stack and the other arguments
    ([conv_arguments ~from:1]). *)
| ca3_const_inst pb k h1 p1 a1 args1 s1 h2 p2 a2 args2 s2 kn ls1 ls2 :
    dec_const D h1 p1 = Some kn → dec_const D h2 p2 = Some kn →
    compare_stack3 (Z3app (a1 :: args1) :: s1) (Z3app (a2 :: args2) :: s2) = true →
    dec_inst (dec_level D) h1 a1 = Some ls1 → dec_inst (dec_level D) h2 a2 = Some ls2 →
    inst_conv3 ls1 ls2 →
    conv_stack3_with k h1 s1 h2 s2 → conv_args3_with k h1 args1 h2 args2 →
    conv_atom3_with pb k h1 (A3id p1) (Z3app (a1 :: args1) :: s1) h2 (A3id p2) (Z3app (a2 :: args2) :: s2)
(** Two universe-polymorphic inductive types (vconv.ml:129-152, a
    non-cumulative inductive type): as [ca3_const_inst]. *)
| ca3_ind_inst pb k h1 p1 a1 args1 s1 h2 p2 a2 args2 s2 ind ls1 ls2 :
    dec_ind D p1 = Some ind → dec_ind D p2 = Some ind →
    compare_stack3 (Z3app (a1 :: args1) :: s1) (Z3app (a2 :: args2) :: s2) = true →
    dec_inst (dec_level D) h1 a1 = Some ls1 → dec_inst (dec_level D) h2 a2 = Some ls2 →
    inst_conv3 ls1 ls2 →
    conv_stack3_with k h1 s1 h2 s2 → conv_args3_with k h1 args1 h2 args2 →
    conv_atom3_with pb k h1 (A3ind p1) (Z3app (a1 :: args1) :: s1) h2 (A3ind p2) (Z3app (a2 :: args2) :: s2)

with conv_stack3_with : nat → heap → list zip3 → heap → list zip3 → Prop :=
| cs3_nil k h1 h2 : conv_stack3_with k h1 [] h2 []
| cs3_app k h1 a1 s1 h2 a2 s2 :
    conv_args3_with k h1 a1 h2 a2 → conv_stack3_with k h1 s1 h2 s2 →
    conv_stack3_with k h1 (Z3app a1 :: s1) h2 (Z3app a2 :: s2)
| cs3_switch k h1 z1 s1 h2 z2 s2 sw1 sw2 rt1 rt2 tc1 tc2 h1' vt1 h2' vt2 :
    read_switch h1 z1 sw1 → read_switch h2 z2 sw2 →
    read_annot h1 (s3_annot sw1) rt1 tc1 → read_annot h2 (s3_annot sw2) rt2 tc2 →
    rt1 = rt2 →
    type_of_switch3_with S1 h1 sw1 h1' vt1 → type_of_switch3_with S2 h2 sw2 h2' vt2 →
    conv3_with Conv k h1' vt1 h2' vt2 →
    conv_branches3_with k h1 sw1 tc1 h2 sw2 tc2 rt1 →
    conv_stack3_with k h1 s1 h2 s2 →
    conv_stack3_with k h1 (Z3switch z1 :: s1) h2 (Z3switch z2 :: s2)
(** [conv_fix], then the arguments (vconv.ml:180-182). *)
| cs3_fix k h1 f1 a1 s1 h2 f2 a2 s2 :
    conv_fix3_with k h1 f1 h2 f2 → conv_args3_with k h1 a1 h2 a2 → conv_stack3_with k h1 s1 h2 s2 →
    conv_stack3_with k h1 (Z3fix f1 a1 :: s1) h2 (Z3fix f2 a2 :: s2)
(** Two projections: the same index (vconv.ml:192-194). *)
| cs3_proj k h1 n s1 h2 s2 :
    conv_stack3_with k h1 s1 h2 s2 →
    conv_stack3_with k h1 (Z3proj n :: s1) h2 (Z3proj n :: s2)

(** [branch_of_switch k sw] on both sides, compared constructor by
    constructor at [k + arity]. *)
with conv_branches3_with : nat → heap → vswitch3 → bool → heap → vswitch3 → bool →
                      list (Z * Z) → Prop :=
| cb3_nil k h1 sw1 tc1 h2 sw2 tc2 : conv_branches3_with k h1 sw1 tc1 h2 sw2 tc2 []
| cb3_cons k h1 sw1 tc1 h2 sw2 tc2 tag ar rt h1a a1 h1' r1 h2a a2 h2' r2 :
    branch_arg3 D S1 h1 k tag ar h1a a1 → branch_arg3 D S2 h2 k tag ar h2a a2 →
    apply_switch3_with S1 h1a sw1 tc1 a1 h1' r1 → apply_switch3_with S2 h2a sw2 tc2 a2 h2' r2 →
    conv3_with Conv (k + Z.to_nat ar) h1' r1 h2' r2 →
    conv_branches3_with k h1 sw1 tc1 h2 sw2 tc2 rt →
    conv_branches3_with k h1 sw1 tc1 h2 sw2 tc2 ((tag, ar) :: rt)

(** [conv_arguments] and the fields of two blocks: same number, pairwise. *)
with conv_args3_with : nat → heap → list word → heap → list word → Prop :=
| ca3_nil k h1 h2 : conv_args3_with k h1 [] h2 []
| ca3_cons k h1 w1 ws1 h2 w2 ws2 :
    conv3_with Conv k h1 w1 h2 w2 → conv_args3_with k h1 ws1 h2 ws2 →
    conv_args3_with k h1 (w1 :: ws1) h2 (w2 :: ws2)

(** [conv_fix] (vconv.ml:204-212): [check_fix] (the same function, the same
    number of functions, the same recursive arguments: the operand of the
    GRABREC of each function, [unsafe_rec_arg]), then [reduce_fix] on both
    sides: the types compared at [k], the bodies with [conv_fun] at
    [k + n], whose fresh variables [k .. k + n - 1] are the functions of
    the copies. *)
with conv_fix3_with : nat → heap → word → heap → word → Prop :=
| cfix3 k h1 f1 h2 f2 b1 i fs1 cs1 tcs1 inf1 b2 fs2 cs2 tcs2 inf2 tys1 tys2 h1' bs1 h2' bs2 :
    read_fix h1 f1 b1 i fs1 cs1 tcs1 inf1 → read_fix h2 f2 b2 i fs2 cs2 tcs2 inf2 →
    length tcs1 = length tcs2 →
    Forall2 (λ c1 c2, ∃ r, operand (sd_prog S1) (c1 + 1) = Some r ∧
                           operand (sd_prog S2) (c2 + 1) = Some r) cs1 cs2 →
    Forall2 (λ tc hr, run S1 (fixtype_st tc (ptr_word b1 (inf1 - 2)) h1) hr.1 hr.2) tcs1 tys1 →
    Forall2 (λ tc hr, run S2 (fixtype_st tc (ptr_word b2 (inf2 - 2)) h2) hr.1 hr.2) tcs2 tys2 →
    mk_fix_body3 S1 h1 k fs1 cs1 inf1 h1' bs1 → mk_fix_body3 S2 h2 k fs2 cs2 inf2 h2' bs2 →
    conv_tys3_with k tys1 tys2 → conv_funs3_with (k + length tcs1) h1' bs1 h2' bs2 →
    conv_fix3_with k h1 f1 h2 f2

(** [conv_cofix] (vconv.ml:214-221): [check_cofix] (the same position in
    the block, the same number of cofixpoints, vmvalues.ml:590-592), then
    [reduce_cofix] on both sides: the types compared at [k], the bodies,
    which are values, with [conv_val] at [k + n] (each result in its own
    heap, as the types). *)
with conv_cofix3_with : nat → heap → word → heap → word → Prop :=
| ccofix3 k h1 cf1 h2 cf2 fs1 tcs1 cfs1 fs2 tcs2 cfs2 i tys1 tys2 bds1 bds2 :
    read_cofix S1 h1 cf1 fs1 tcs1 cfs1 → read_cofix S2 h2 cf2 fs2 tcs2 cfs2 →
    current_cofix3 cf1 cfs1 i → current_cofix3 cf2 cfs2 i →
    length tcs1 = length tcs2 →
    Forall2 (λ tc hr, run S1 (fixtype_st tc cf1 h1) hr.1 hr.2) tcs1 tys1 →
    Forall2 (λ tc hr, run S2 (fixtype_st tc cf2 h2) hr.1 hr.2) tcs2 tys2 →
    Forall2 (λ cfj hr, ∃ c, code_of h1 cfj = Some c ∧
               mk_cofix_body3_with D S1 h1 k fs1 (length tcs1) c hr.1 hr.2) cfs1 bds1 →
    Forall2 (λ cfj hr, ∃ c, code_of h2 cfj = Some c ∧
               mk_cofix_body3_with D S2 h2 k fs2 (length tcs2) c hr.1 hr.2) cfs2 bds2 →
    conv_tys3_with k tys1 tys2 → conv_tys3_with (k + length tcs1) bds1 bds2 →
    conv_cofix3_with k h1 cf1 h2 cf2

(** The types: each result in its own heap. *)
with conv_tys3_with : nat → list (heap * word) → list (heap * word) → Prop :=
| ct3_nil k : conv_tys3_with k [] []
| ct3_cons k h1 w1 t1 h2 w2 t2 :
    conv3_with Conv k h1 w1 h2 w2 → conv_tys3_with k t1 t2 → conv_tys3_with k ((h1, w1) :: t1) ((h2, w2) :: t2)

(** The bodies. *)
with conv_funs3_with : nat → heap → list word → heap → list word → Prop :=
| cfs3_nil k h1 h2 : conv_funs3_with k h1 [] h2 []
| cfs3_cons k h1 f1 fs1 h2 f2 fs2 :
    conv_fun3_with Conv k h1 f1 h2 f2 → conv_funs3_with k h1 fs1 h2 fs2 →
    conv_funs3_with k h1 (f1 :: fs1) h2 (f2 :: fs2).

(** The mutual induction principle of [conv3_with], as generated by
    [Scheme conv3_with_mut := Induction for conv3_with Sort Prop with ...], which takes
    about 3 s. *)
Definition conv3_with_mut
  (P : ∀ pb k h1 w1 h2 w2, conv3_with pb k h1 w1 h2 w2 → Prop)
  (P0 : ∀ pb k h1 d1 h2 d2, conv_whd3_with pb k h1 d1 h2 d2 → Prop)
  (P1 : ∀ pb k h1 f1 h2 f2, conv_fun3_with pb k h1 f1 h2 f2 → Prop)
  (P2 : ∀ pb k h1 a1 s1 h2 a2 s2, conv_atom3_with pb k h1 a1 s1 h2 a2 s2 → Prop)
  (P3 : ∀ k h1 s1 h2 s2, conv_stack3_with k h1 s1 h2 s2 → Prop)
  (P4 : ∀ k h1 sw1 tc1 h2 sw2 tc2 rt, conv_branches3_with k h1 sw1 tc1 h2 sw2 tc2 rt → Prop)
  (P5 : ∀ k h1 ws1 h2 ws2, conv_args3_with k h1 ws1 h2 ws2 → Prop)
  (P6 : ∀ k h1 f1 h2 f2, conv_fix3_with k h1 f1 h2 f2 → Prop)
  (P7 : ∀ k h1 cf1 h2 cf2, conv_cofix3_with k h1 cf1 h2 cf2 → Prop)
  (P8 : ∀ k t1 t2, conv_tys3_with k t1 t2 → Prop)
  (P9 : ∀ k h1 fs1 h2 fs2, conv_funs3_with k h1 fs1 h2 fs2 → Prop)
  (fc3_whd : ∀ pb k h1 w1 h2 w2 d1 d2 (w : whd_val3 S1 h1 w1 d1) (w0 : whd_val3 S2 h2 w2 d2)
     (c : conv_whd3_with pb k h1 d1 h2 d2), P0 pb k h1 d1 h2 d2 c →
     P pb k h1 w1 h2 w2 (c3_whd pb k h1 w1 h2 w2 d1 d2 w w0 c))
  (fcw3_prod : ∀ pb k h1 d1 c1 h2 d2 c2 (c : conv3_with Conv k h1 d1 h2 d2), P Conv k h1 d1 h2 d2 c →
     ∀ c0 : conv_fun3_with pb k h1 c1 h2 c2, P1 pb k h1 c1 h2 c2 c0 →
     P0 pb k h1 (W3prod d1 c1) h2 (W3prod d2 c2) (cw3_prod pb k h1 d1 c1 h2 d2 c2 c c0))
  (fcw3_fun : ∀ pb k h1 f1 h2 f2 (c : conv_fun3_with Conv k h1 f1 h2 f2), P1 Conv k h1 f1 h2 f2 c →
     P0 pb k h1 (W3fun f1) h2 (W3fun f2) (cw3_fun pb k h1 f1 h2 f2 c))
  (fcw3_const : ∀ pb k h1 h2 n, P0 pb k h1 (W3const n) h2 (W3const n) (cw3_const pb k h1 h2 n))
  (fcw3_block : ∀ pb k h1 h2 tag fs1 fs2 (c : conv_args3_with k h1 fs1 h2 fs2), P5 k h1 fs1 h2 fs2 c →
     P0 pb k h1 (W3block tag fs1) h2 (W3block tag fs2) (cw3_block pb k h1 h2 tag fs1 fs2 c))
  (fcw3_accu : ∀ pb k h1 w1 a1 s1 h2 w2 a2 s2 (c : conv_atom3_with pb k h1 a1 s1 h2 a2 s2),
     P2 pb k h1 a1 s1 h2 a2 s2 c →
     P0 pb k h1 (W3accu w1 a1 s1) h2 (W3accu w2 a2 s2) (cw3_accu pb k h1 w1 a1 s1 h2 w2 a2 s2 c))
  (fcw3_eta : ∀ pb k h1 d1 h2 d2 h1' r1 h2' r2 (e : xorb (is_fun3 d1) (is_fun3 d2) = true)
     (a : apply_whd3_with D S1 h1 k d1 h1' r1) (a0 : apply_whd3_with D S2 h2 k d2 h2' r2)
     (c : conv3_with Conv (S k) h1' r1 h2' r2), P Conv (S k) h1' r1 h2' r2 c →
     P0 pb k h1 d1 h2 d2 (cw3_eta pb k h1 d1 h2 d2 h1' r1 h2' r2 e a a0 c))
  (fcw3_fix : ∀ pb k h1 w1 f1 h2 w2 f2 (c : conv_fix3_with k h1 f1 h2 f2), P6 k h1 f1 h2 f2 c →
     P0 pb k h1 (W3fix w1 f1 None) h2 (W3fix w2 f2 None) (cw3_fix pb k h1 w1 f1 h2 w2 f2 c))
  (fcw3_fix_app : ∀ pb k h1 w1 f1 a1 h2 w2 f2 a2 (e : length a1 = length a2)
     (c : conv_fix3_with k h1 f1 h2 f2), P6 k h1 f1 h2 f2 c →
     ∀ c0 : conv_args3_with k h1 a1 h2 a2, P5 k h1 a1 h2 a2 c0 →
     P0 pb k h1 (W3fix w1 f1 (Some a1)) h2 (W3fix w2 f2 (Some a2))
       (cw3_fix_app pb k h1 w1 f1 a1 h2 w2 f2 a2 e c c0))
  (fcw3_cofix : ∀ pb k h1 w1 cf1 h2 w2 cf2 (c : conv_cofix3_with k h1 cf1 h2 cf2), P7 k h1 cf1 h2 cf2 c →
     P0 pb k h1 (W3cofix w1 cf1 None) h2 (W3cofix w2 cf2 None) (cw3_cofix pb k h1 w1 cf1 h2 w2 cf2 c))
  (fcw3_cofix_app : ∀ pb k h1 w1 cf1 a1 h2 w2 cf2 a2 (e : length a1 = length a2)
     (c : conv_cofix3_with k h1 cf1 h2 cf2), P7 k h1 cf1 h2 cf2 c →
     ∀ c0 : conv_args3_with k h1 a1 h2 a2, P5 k h1 a1 h2 a2 c0 →
     P0 pb k h1 (W3cofix w1 cf1 (Some a1)) h2 (W3cofix w2 cf2 (Some a2))
       (cw3_cofix_app pb k h1 w1 cf1 a1 h2 w2 cf2 a2 e c c0))
  (fcw3_array : ∀ pb k h1 es1 d1 h2 es2 d2 (e : length es1 = length es2)
     (c : conv_args3_with k h1 es1 h2 es2), P5 k h1 es1 h2 es2 c →
     ∀ c0 : conv3_with Conv k h1 d1 h2 d2, P Conv k h1 d1 h2 d2 c0 →
     P0 pb k h1 (W3array es1 d1) h2 (W3array es2 d2) (cw3_array pb k h1 es1 d1 h2 es2 d2 e c c0))
  (fcf3 : ∀ pb k h1 f1 h2 f2 a1 a2 h1' r1 h2' r2 (w : whd_val3 S1 h1 f1 (W3fun f1))
     (w0 : whd_val3 S2 h2 f2 (W3fun f2)) (e : closure_arity3 S1 h1 f1 = Some a1)
     (e0 : closure_arity3 S2 h2 f2 = Some a2) (l : 0 < Z.min a1 a2)
     (a : apply_fresh3_with D S1 h1 f1 k (Z.to_nat (Z.min a1 a2)) h1' r1)
     (a0 : apply_fresh3_with D S2 h2 f2 k (Z.to_nat (Z.min a1 a2)) h2' r2)
     (c : conv3_with pb (k + Z.to_nat (Z.min a1 a2))%nat h1' r1 h2' r2),
     P pb (k + Z.to_nat (Z.min a1 a2))%nat h1' r1 h2' r2 c →
     P1 pb k h1 f1 h2 f2 (cf3 pb k h1 f1 h2 f2 a1 a2 h1' r1 h2' r2 w w0 e e0 l a a0 c))
  (fca3_ind : ∀ pb k h1 p1 s1 h2 p2 s2 ind (e : dec_ind D p1 = Some ind) (e0 : dec_ind D p2 = Some ind)
     (e1 : compare_stack3 s1 s2 = true) (c : conv_stack3_with k h1 s1 h2 s2), P3 k h1 s1 h2 s2 c →
     P2 pb k h1 (A3ind p1) s1 h2 (A3ind p2) s2 (ca3_ind pb k h1 p1 s1 h2 p2 s2 ind e e0 e1 c))
  (fca3_rel : ∀ pb k h1 a1 s1 h2 a2 s2 n (i : id_level3 D h1 a1 n) (i0 : id_level3 D h2 a2 n)
     (e : compare_stack3 s1 s2 = true) (c : conv_stack3_with k h1 s1 h2 s2), P3 k h1 s1 h2 s2 c →
     P2 pb k h1 a1 s1 h2 a2 s2 (ca3_rel pb k h1 a1 s1 h2 a2 s2 n i i0 e c))
  (fca3_const : ∀ pb k h1 p1 s1 h2 p2 s2 kn (e : dec_const D h1 p1 = Some kn)
     (e0 : dec_const D h2 p2 = Some kn) (e1 : compare_stack3 s1 s2 = true)
     (c : conv_stack3_with k h1 s1 h2 s2), P3 k h1 s1 h2 s2 c →
     P2 pb k h1 (A3id p1) s1 h2 (A3id p2) s2 (ca3_const pb k h1 p1 s1 h2 p2 s2 kn e e0 e1 c))
  (fca3_sort : ∀ pb k h1 p1 s1 h2 p2 s2 so1 so2 (e : dec_sort D p1 = Some so1)
     (e0 : dec_sort D p2 = Some so2) (s : sort_conv pb so1 so2),
     P2 pb k h1 (A3sort p1) s1 h2 (A3sort p2) s2 (ca3_sort pb k h1 p1 s1 h2 p2 s2 so1 so2 e e0 s))
  (fca3_sort_inst : ∀ pb k h1 a1 s1 h2 a2 s2 so1 so2 (s : sort3 D h1 a1 so1) (s0 : sort3 D h2 a2 so2)
     (s3 : sort_conv pb so1 so2),
     P2 pb k h1 a1 s1 h2 a2 s2 (ca3_sort_inst pb k h1 a1 s1 h2 a2 s2 so1 so2 s s0 s3))
  (fca3_const_inst : ∀ pb k h1 p1 a1 args1 s1 h2 p2 a2 args2 s2 kn ls1 ls2
     (e : dec_const D h1 p1 = Some kn) (e0 : dec_const D h2 p2 = Some kn)
     (e1 : compare_stack3 (Z3app (a1 :: args1) :: s1) (Z3app (a2 :: args2) :: s2) = true)
     (e2 : dec_inst (dec_level D) h1 a1 = Some ls1) (e3 : dec_inst (dec_level D) h2 a2 = Some ls2)
     (i : inst_conv3 ls1 ls2) (c : conv_stack3_with k h1 s1 h2 s2), P3 k h1 s1 h2 s2 c →
     ∀ c0 : conv_args3_with k h1 args1 h2 args2, P5 k h1 args1 h2 args2 c0 →
     P2 pb k h1 (A3id p1) (Z3app (a1 :: args1) :: s1) h2 (A3id p2) (Z3app (a2 :: args2) :: s2)
       (ca3_const_inst pb k h1 p1 a1 args1 s1 h2 p2 a2 args2 s2 kn ls1 ls2 e e0 e1 e2 e3 i c c0))
  (fca3_ind_inst : ∀ pb k h1 p1 a1 args1 s1 h2 p2 a2 args2 s2 ind ls1 ls2
     (e : dec_ind D p1 = Some ind) (e0 : dec_ind D p2 = Some ind)
     (e1 : compare_stack3 (Z3app (a1 :: args1) :: s1) (Z3app (a2 :: args2) :: s2) = true)
     (e2 : dec_inst (dec_level D) h1 a1 = Some ls1) (e3 : dec_inst (dec_level D) h2 a2 = Some ls2)
     (i : inst_conv3 ls1 ls2) (c : conv_stack3_with k h1 s1 h2 s2), P3 k h1 s1 h2 s2 c →
     ∀ c0 : conv_args3_with k h1 args1 h2 args2, P5 k h1 args1 h2 args2 c0 →
     P2 pb k h1 (A3ind p1) (Z3app (a1 :: args1) :: s1) h2 (A3ind p2) (Z3app (a2 :: args2) :: s2)
       (ca3_ind_inst pb k h1 p1 a1 args1 s1 h2 p2 a2 args2 s2 ind ls1 ls2 e e0 e1 e2 e3 i c c0))
  (fcs3_nil : ∀ k h1 h2, P3 k h1 [] h2 [] (cs3_nil k h1 h2))
  (fcs3_app : ∀ k h1 a1 s1 h2 a2 s2 (c : conv_args3_with k h1 a1 h2 a2), P5 k h1 a1 h2 a2 c →
     ∀ c0 : conv_stack3_with k h1 s1 h2 s2, P3 k h1 s1 h2 s2 c0 →
     P3 k h1 (Z3app a1 :: s1) h2 (Z3app a2 :: s2) (cs3_app k h1 a1 s1 h2 a2 s2 c c0))
  (fcs3_switch : ∀ k h1 z1 s1 h2 z2 s2 sw1 sw2 rt1 rt2 tc1 tc2 h1' vt1 h2' vt2
     (r : read_switch h1 z1 sw1) (r0 : read_switch h2 z2 sw2)
     (r1 : read_annot h1 (s3_annot sw1) rt1 tc1) (r2 : read_annot h2 (s3_annot sw2) rt2 tc2)
     (e : rt1 = rt2) (t : type_of_switch3_with S1 h1 sw1 h1' vt1) (t0 : type_of_switch3_with S2 h2 sw2 h2' vt2)
     (c : conv3_with Conv k h1' vt1 h2' vt2), P Conv k h1' vt1 h2' vt2 c →
     ∀ c0 : conv_branches3_with k h1 sw1 tc1 h2 sw2 tc2 rt1, P4 k h1 sw1 tc1 h2 sw2 tc2 rt1 c0 →
     ∀ c1 : conv_stack3_with k h1 s1 h2 s2, P3 k h1 s1 h2 s2 c1 →
     P3 k h1 (Z3switch z1 :: s1) h2 (Z3switch z2 :: s2)
       (cs3_switch k h1 z1 s1 h2 z2 s2 sw1 sw2 rt1 rt2 tc1 tc2 h1' vt1 h2' vt2 r r0 r1 r2 e t t0 c c0 c1))
  (fcs3_fix : ∀ k h1 f1 a1 s1 h2 f2 a2 s2 (c : conv_fix3_with k h1 f1 h2 f2), P6 k h1 f1 h2 f2 c →
     ∀ c0 : conv_args3_with k h1 a1 h2 a2, P5 k h1 a1 h2 a2 c0 →
     ∀ c1 : conv_stack3_with k h1 s1 h2 s2, P3 k h1 s1 h2 s2 c1 →
     P3 k h1 (Z3fix f1 a1 :: s1) h2 (Z3fix f2 a2 :: s2) (cs3_fix k h1 f1 a1 s1 h2 f2 a2 s2 c c0 c1))
  (fcs3_proj : ∀ k h1 n s1 h2 s2 (c : conv_stack3_with k h1 s1 h2 s2), P3 k h1 s1 h2 s2 c →
     P3 k h1 (Z3proj n :: s1) h2 (Z3proj n :: s2) (cs3_proj k h1 n s1 h2 s2 c))
  (fcb3_nil : ∀ k h1 sw1 tc1 h2 sw2 tc2, P4 k h1 sw1 tc1 h2 sw2 tc2 [] (cb3_nil k h1 sw1 tc1 h2 sw2 tc2))
  (fcb3_cons : ∀ k h1 sw1 tc1 h2 sw2 tc2 tag ar rt h1a a1 h1' r1 h2a a2 h2' r2
     (b : branch_arg3 D S1 h1 k tag ar h1a a1) (b0 : branch_arg3 D S2 h2 k tag ar h2a a2)
     (a : apply_switch3_with S1 h1a sw1 tc1 a1 h1' r1) (a0 : apply_switch3_with S2 h2a sw2 tc2 a2 h2' r2)
     (c : conv3_with Conv (k + Z.to_nat ar)%nat h1' r1 h2' r2), P Conv (k + Z.to_nat ar)%nat h1' r1 h2' r2 c →
     ∀ c0 : conv_branches3_with k h1 sw1 tc1 h2 sw2 tc2 rt, P4 k h1 sw1 tc1 h2 sw2 tc2 rt c0 →
     P4 k h1 sw1 tc1 h2 sw2 tc2 ((tag, ar) :: rt)
       (cb3_cons k h1 sw1 tc1 h2 sw2 tc2 tag ar rt h1a a1 h1' r1 h2a a2 h2' r2 b b0 a a0 c c0))
  (fca3_nil : ∀ k h1 h2, P5 k h1 [] h2 [] (ca3_nil k h1 h2))
  (fca3_cons : ∀ k h1 w1 ws1 h2 w2 ws2 (c : conv3_with Conv k h1 w1 h2 w2), P Conv k h1 w1 h2 w2 c →
     ∀ c0 : conv_args3_with k h1 ws1 h2 ws2, P5 k h1 ws1 h2 ws2 c0 →
     P5 k h1 (w1 :: ws1) h2 (w2 :: ws2) (ca3_cons k h1 w1 ws1 h2 w2 ws2 c c0))
  (fcfix3 : ∀ k h1 f1 h2 f2 b1 i fs1 cs1 tcs1 inf1 b2 fs2 cs2 tcs2 inf2 tys1 tys2 h1' bs1 h2' bs2
     (r : read_fix h1 f1 b1 i fs1 cs1 tcs1 inf1) (r0 : read_fix h2 f2 b2 i fs2 cs2 tcs2 inf2)
     (e : length tcs1 = length tcs2)
     (f : Forall2 (λ c1 c2, ∃ r, operand (sd_prog S1) (c1 + 1) = Some r ∧
                                 operand (sd_prog S2) (c2 + 1) = Some r) cs1 cs2)
     (f0 : Forall2 (λ tc hr, run S1 (fixtype_st tc (ptr_word b1 (inf1 - 2)) h1) hr.1 hr.2) tcs1 tys1)
     (f3 : Forall2 (λ tc hr, run S2 (fixtype_st tc (ptr_word b2 (inf2 - 2)) h2) hr.1 hr.2) tcs2 tys2)
     (m : mk_fix_body3 S1 h1 k fs1 cs1 inf1 h1' bs1) (m0 : mk_fix_body3 S2 h2 k fs2 cs2 inf2 h2' bs2)
     (c : conv_tys3_with k tys1 tys2), P8 k tys1 tys2 c →
     ∀ c0 : conv_funs3_with (k + length tcs1)%nat h1' bs1 h2' bs2, P9 (k + length tcs1)%nat h1' bs1 h2' bs2 c0 →
     P6 k h1 f1 h2 f2 (cfix3 k h1 f1 h2 f2 b1 i fs1 cs1 tcs1 inf1 b2 fs2 cs2 tcs2 inf2 tys1 tys2
                         h1' bs1 h2' bs2 r r0 e f f0 f3 m m0 c c0))
  (fccofix3 : ∀ k h1 cf1 h2 cf2 fs1 tcs1 cfs1 fs2 tcs2 cfs2 i tys1 tys2 bds1 bds2
     (r : read_cofix S1 h1 cf1 fs1 tcs1 cfs1) (r0 : read_cofix S2 h2 cf2 fs2 tcs2 cfs2)
     (c : current_cofix3 cf1 cfs1 i) (c0 : current_cofix3 cf2 cfs2 i) (e : length tcs1 = length tcs2)
     (f : Forall2 (λ tc hr, run S1 (fixtype_st tc cf1 h1) hr.1 hr.2) tcs1 tys1)
     (f0 : Forall2 (λ tc hr, run S2 (fixtype_st tc cf2 h2) hr.1 hr.2) tcs2 tys2)
     (f1 : Forall2 (λ cfj hr, ∃ c, code_of h1 cfj = Some c ∧
              mk_cofix_body3_with D S1 h1 k fs1 (length tcs1) c hr.1 hr.2) cfs1 bds1)
     (f2 : Forall2 (λ cfj hr, ∃ c, code_of h2 cfj = Some c ∧
              mk_cofix_body3_with D S2 h2 k fs2 (length tcs2) c hr.1 hr.2) cfs2 bds2)
     (c1 : conv_tys3_with k tys1 tys2), P8 k tys1 tys2 c1 →
     ∀ c2 : conv_tys3_with (k + length tcs1)%nat bds1 bds2, P8 (k + length tcs1)%nat bds1 bds2 c2 →
     P7 k h1 cf1 h2 cf2 (ccofix3 k h1 cf1 h2 cf2 fs1 tcs1 cfs1 fs2 tcs2 cfs2 i tys1 tys2 bds1 bds2
                           r r0 c c0 e f f0 f1 f2 c1 c2))
  (fct3_nil : ∀ k, P8 k [] [] (ct3_nil k))
  (fct3_cons : ∀ k h1 w1 t1 h2 w2 t2 (c : conv3_with Conv k h1 w1 h2 w2), P Conv k h1 w1 h2 w2 c →
     ∀ c0 : conv_tys3_with k t1 t2, P8 k t1 t2 c0 →
     P8 k ((h1, w1) :: t1) ((h2, w2) :: t2) (ct3_cons k h1 w1 t1 h2 w2 t2 c c0))
  (fcfs3_nil : ∀ k h1 h2, P9 k h1 [] h2 [] (cfs3_nil k h1 h2))
  (fcfs3_cons : ∀ k h1 f1 fs1 h2 f2 fs2 (c : conv_fun3_with Conv k h1 f1 h2 f2), P1 Conv k h1 f1 h2 f2 c →
     ∀ c0 : conv_funs3_with k h1 fs1 h2 fs2, P9 k h1 fs1 h2 fs2 c0 →
     P9 k h1 (f1 :: fs1) h2 (f2 :: fs2) (cfs3_cons k h1 f1 fs1 h2 f2 fs2 c c0)) :
  ∀ pb k h1 w1 h2 w2 (c : conv3_with pb k h1 w1 h2 w2), P pb k h1 w1 h2 w2 c :=
  fix F pb k h1 w1 h2 w2 c {struct c} : P pb k h1 w1 h2 w2 c :=
    match c in conv3_with pb k h1 w1 h2 w2 return P pb k h1 w1 h2 w2 c with
    | c3_whd pb k h1 w1 h2 w2 d1 d2 w w0 c => fc3_whd pb k h1 w1 h2 w2 d1 d2 w w0 c (F0 pb k h1 d1 h2 d2 c)
    end
  with F0 pb k h1 d1 h2 d2 c {struct c} : P0 pb k h1 d1 h2 d2 c :=
    match c in conv_whd3_with pb k h1 d1 h2 d2 return P0 pb k h1 d1 h2 d2 c with
    | cw3_prod pb k h1 d1 c1 h2 d2 c2 c c0 => fcw3_prod pb k h1 d1 c1 h2 d2 c2 c (F Conv k h1 d1 h2 d2 c) c0 (F1 pb k h1 c1 h2 c2 c0)
    | cw3_fun pb k h1 f1 h2 f2 c => fcw3_fun pb k h1 f1 h2 f2 c (F1 Conv k h1 f1 h2 f2 c)
    | cw3_const pb k h1 h2 n => fcw3_const pb k h1 h2 n
    | cw3_block pb k h1 h2 tag fs1 fs2 c => fcw3_block pb k h1 h2 tag fs1 fs2 c (F5 k h1 fs1 h2 fs2 c)
    | cw3_accu pb k h1 w1 a1 s1 h2 w2 a2 s2 c => fcw3_accu pb k h1 w1 a1 s1 h2 w2 a2 s2 c (F2 pb k h1 a1 s1 h2 a2 s2 c)
    | cw3_eta pb k h1 d1 h2 d2 h1' r1 h2' r2 e a a0 c => fcw3_eta pb k h1 d1 h2 d2 h1' r1 h2' r2 e a a0 c (F Conv (S k) h1' r1 h2' r2 c)
    | cw3_fix pb k h1 w1 f1 h2 w2 f2 c => fcw3_fix pb k h1 w1 f1 h2 w2 f2 c (F6 k h1 f1 h2 f2 c)
    | cw3_fix_app pb k h1 w1 f1 a1 h2 w2 f2 a2 e c c0 =>
        fcw3_fix_app pb k h1 w1 f1 a1 h2 w2 f2 a2 e c (F6 k h1 f1 h2 f2 c) c0 (F5 k h1 a1 h2 a2 c0)
    | cw3_cofix pb k h1 w1 cf1 h2 w2 cf2 c => fcw3_cofix pb k h1 w1 cf1 h2 w2 cf2 c (F7 k h1 cf1 h2 cf2 c)
    | cw3_cofix_app pb k h1 w1 cf1 a1 h2 w2 cf2 a2 e c c0 =>
        fcw3_cofix_app pb k h1 w1 cf1 a1 h2 w2 cf2 a2 e c (F7 k h1 cf1 h2 cf2 c) c0 (F5 k h1 a1 h2 a2 c0)
    | cw3_array pb k h1 es1 d1 h2 es2 d2 e c c0 =>
        fcw3_array pb k h1 es1 d1 h2 es2 d2 e c (F5 k h1 es1 h2 es2 c) c0 (F Conv k h1 d1 h2 d2 c0)
    end
  with F1 pb k h1 f1 h2 f2 c {struct c} : P1 pb k h1 f1 h2 f2 c :=
    match c in conv_fun3_with pb k h1 f1 h2 f2 return P1 pb k h1 f1 h2 f2 c with
    | cf3 pb k h1 f1 h2 f2 a1 a2 h1' r1 h2' r2 w w0 e e0 l a a0 c =>
        fcf3 pb k h1 f1 h2 f2 a1 a2 h1' r1 h2' r2 w w0 e e0 l a a0 c (F pb (k + Z.to_nat (Z.min a1 a2))%nat h1' r1 h2' r2 c)
    end
  with F2 pb k h1 a1 s1 h2 a2 s2 c {struct c} : P2 pb k h1 a1 s1 h2 a2 s2 c :=
    match c in conv_atom3_with pb k h1 a1 s1 h2 a2 s2 return P2 pb k h1 a1 s1 h2 a2 s2 c with
    | ca3_ind pb k h1 p1 s1 h2 p2 s2 ind e e0 e1 c => fca3_ind pb k h1 p1 s1 h2 p2 s2 ind e e0 e1 c (F3 k h1 s1 h2 s2 c)
    | ca3_rel pb k h1 a1 s1 h2 a2 s2 n i i0 e c => fca3_rel pb k h1 a1 s1 h2 a2 s2 n i i0 e c (F3 k h1 s1 h2 s2 c)
    | ca3_const pb k h1 p1 s1 h2 p2 s2 kn e e0 e1 c => fca3_const pb k h1 p1 s1 h2 p2 s2 kn e e0 e1 c (F3 k h1 s1 h2 s2 c)
    | ca3_sort pb k h1 p1 s1 h2 p2 s2 so1 so2 e e0 s => fca3_sort pb k h1 p1 s1 h2 p2 s2 so1 so2 e e0 s
    | ca3_sort_inst pb k h1 a1 s1 h2 a2 s2 so1 so2 s s0 s3 => fca3_sort_inst pb k h1 a1 s1 h2 a2 s2 so1 so2 s s0 s3
    | ca3_const_inst pb k h1 p1 a1 args1 s1 h2 p2 a2 args2 s2 kn ls1 ls2 e e0 e1 e2 e3 i c c0 =>
        fca3_const_inst pb k h1 p1 a1 args1 s1 h2 p2 a2 args2 s2 kn ls1 ls2 e e0 e1 e2 e3 i
          c (F3 k h1 s1 h2 s2 c) c0 (F5 k h1 args1 h2 args2 c0)
    | ca3_ind_inst pb k h1 p1 a1 args1 s1 h2 p2 a2 args2 s2 ind ls1 ls2 e e0 e1 e2 e3 i c c0 =>
        fca3_ind_inst pb k h1 p1 a1 args1 s1 h2 p2 a2 args2 s2 ind ls1 ls2 e e0 e1 e2 e3 i
          c (F3 k h1 s1 h2 s2 c) c0 (F5 k h1 args1 h2 args2 c0)
    end
  with F3 k h1 s1 h2 s2 c {struct c} : P3 k h1 s1 h2 s2 c :=
    match c in conv_stack3_with k h1 s1 h2 s2 return P3 k h1 s1 h2 s2 c with
    | cs3_nil k h1 h2 => fcs3_nil k h1 h2
    | cs3_app k h1 a1 s1 h2 a2 s2 c c0 => fcs3_app k h1 a1 s1 h2 a2 s2 c (F5 k h1 a1 h2 a2 c) c0 (F3 k h1 s1 h2 s2 c0)
    | cs3_switch k h1 z1 s1 h2 z2 s2 sw1 sw2 rt1 rt2 tc1 tc2 h1' vt1 h2' vt2 r r0 r1 r2 e t t0 c c0 c1 =>
        fcs3_switch k h1 z1 s1 h2 z2 s2 sw1 sw2 rt1 rt2 tc1 tc2 h1' vt1 h2' vt2 r r0 r1 r2 e t t0
          c (F Conv k h1' vt1 h2' vt2 c) c0 (F4 k h1 sw1 tc1 h2 sw2 tc2 rt1 c0) c1 (F3 k h1 s1 h2 s2 c1)
    | cs3_fix k h1 f1 a1 s1 h2 f2 a2 s2 c c0 c1 =>
        fcs3_fix k h1 f1 a1 s1 h2 f2 a2 s2 c (F6 k h1 f1 h2 f2 c) c0 (F5 k h1 a1 h2 a2 c0) c1 (F3 k h1 s1 h2 s2 c1)
    | cs3_proj k h1 n s1 h2 s2 c => fcs3_proj k h1 n s1 h2 s2 c (F3 k h1 s1 h2 s2 c)
    end
  with F4 k h1 sw1 tc1 h2 sw2 tc2 rt c {struct c} : P4 k h1 sw1 tc1 h2 sw2 tc2 rt c :=
    match c in conv_branches3_with k h1 sw1 tc1 h2 sw2 tc2 rt return P4 k h1 sw1 tc1 h2 sw2 tc2 rt c with
    | cb3_nil k h1 sw1 tc1 h2 sw2 tc2 => fcb3_nil k h1 sw1 tc1 h2 sw2 tc2
    | cb3_cons k h1 sw1 tc1 h2 sw2 tc2 tag ar rt h1a a1 h1' r1 h2a a2 h2' r2 b b0 a a0 c c0 =>
        fcb3_cons k h1 sw1 tc1 h2 sw2 tc2 tag ar rt h1a a1 h1' r1 h2a a2 h2' r2 b b0 a a0
          c (F Conv (k + Z.to_nat ar)%nat h1' r1 h2' r2 c) c0 (F4 k h1 sw1 tc1 h2 sw2 tc2 rt c0)
    end
  with F5 k h1 ws1 h2 ws2 c {struct c} : P5 k h1 ws1 h2 ws2 c :=
    match c in conv_args3_with k h1 ws1 h2 ws2 return P5 k h1 ws1 h2 ws2 c with
    | ca3_nil k h1 h2 => fca3_nil k h1 h2
    | ca3_cons k h1 w1 ws1 h2 w2 ws2 c c0 => fca3_cons k h1 w1 ws1 h2 w2 ws2 c (F Conv k h1 w1 h2 w2 c) c0 (F5 k h1 ws1 h2 ws2 c0)
    end
  with F6 k h1 f1 h2 f2 c {struct c} : P6 k h1 f1 h2 f2 c :=
    match c in conv_fix3_with k h1 f1 h2 f2 return P6 k h1 f1 h2 f2 c with
    | cfix3 k h1 f1 h2 f2 b1 i fs1 cs1 tcs1 inf1 b2 fs2 cs2 tcs2 inf2 tys1 tys2 h1' bs1 h2' bs2 r r0 e f f0 f3 m m0 c c0 =>
        fcfix3 k h1 f1 h2 f2 b1 i fs1 cs1 tcs1 inf1 b2 fs2 cs2 tcs2 inf2 tys1 tys2 h1' bs1 h2' bs2 r r0 e f f0 f3 m m0
          c (F8 k tys1 tys2 c) c0 (F9 (k + length tcs1)%nat h1' bs1 h2' bs2 c0)
    end
  with F7 k h1 cf1 h2 cf2 c {struct c} : P7 k h1 cf1 h2 cf2 c :=
    match c in conv_cofix3_with k h1 cf1 h2 cf2 return P7 k h1 cf1 h2 cf2 c with
    | ccofix3 k h1 cf1 h2 cf2 fs1 tcs1 cfs1 fs2 tcs2 cfs2 i tys1 tys2 bds1 bds2 r r0 c c0 e f f0 f1 f2 c1 c2 =>
        fccofix3 k h1 cf1 h2 cf2 fs1 tcs1 cfs1 fs2 tcs2 cfs2 i tys1 tys2 bds1 bds2 r r0 c c0 e f f0 f1 f2
          c1 (F8 k tys1 tys2 c1) c2 (F8 (k + length tcs1)%nat bds1 bds2 c2)
    end
  with F8 k t1 t2 c {struct c} : P8 k t1 t2 c :=
    match c in conv_tys3_with k t1 t2 return P8 k t1 t2 c with
    | ct3_nil k => fct3_nil k
    | ct3_cons k h1 w1 t1 h2 w2 t2 c c0 => fct3_cons k h1 w1 t1 h2 w2 t2 c (F Conv k h1 w1 h2 w2 c) c0 (F8 k t1 t2 c0)
    end
  with F9 k h1 fs1 h2 fs2 c {struct c} : P9 k h1 fs1 h2 fs2 c :=
    match c in conv_funs3_with k h1 fs1 h2 fs2 return P9 k h1 fs1 h2 fs2 c with
    | cfs3_nil k h1 h2 => fcfs3_nil k h1 h2
    | cfs3_cons k h1 f1 fs1 h2 f2 fs2 c c0 => fcfs3_cons k h1 f1 fs1 h2 f2 fs2 c (F1 Conv k h1 f1 h2 f2 c) c0 (F9 k h1 fs1 h2 fs2 c0)
    end
  for F.

End Conv3.
End Run.

Arguments af {run}. Arguments aw_fun {run}. Arguments aw_accu {run}. Arguments aw_fix {run}.
Arguments aw_cofix {run}. Arguments as_tail {run}. Arguments as_pop {run}. Arguments mcb {run}.
Arguments c3_whd {run}. Arguments cw3_prod {run}. Arguments cw3_fun {run}. Arguments cw3_const {run}.
Arguments cw3_block {run}. Arguments cw3_accu {run}. Arguments cw3_eta {run}. Arguments cw3_fix {run}.
Arguments cw3_fix_app {run}. Arguments cw3_cofix {run}. Arguments cw3_cofix_app {run}.
Arguments cw3_array {run}.
Arguments cf3 {run}. Arguments ca3_ind {run}. Arguments ca3_rel {run}. Arguments ca3_const {run}.
Arguments ca3_sort {run}. Arguments ca3_sort_inst {run}. Arguments ca3_const_inst {run}.
Arguments ca3_ind_inst {run}. Arguments cs3_nil {run}. Arguments cs3_app {run}.
Arguments cs3_switch {run}. Arguments cs3_fix {run}. Arguments cs3_proj {run}.
Arguments cb3_nil {run}. Arguments cb3_cons {run}. Arguments ca3_nil {run}. Arguments ca3_cons {run}.
Arguments cfix3 {run}. Arguments ccofix3 {run}. Arguments ct3_nil {run}. Arguments ct3_cons {run}.
Arguments cfs3_nil {run}. Arguments cfs3_cons {run}.

Abbreviation apply_fresh3 := (apply_fresh3_with run3).
Abbreviation apply_whd3 := (apply_whd3_with run3).
Abbreviation type_of_switch3 := (type_of_switch3_with run3).
Abbreviation apply_switch3 := (apply_switch3_with run3).
Abbreviation mk_cofix_body3 := (mk_cofix_body3_with run3).
Abbreviation conv3 := (conv3_with run3).
Abbreviation conv_whd3 := (conv_whd3_with run3).
Abbreviation conv_fun3 := (conv_fun3_with run3).
Abbreviation conv_atom3 := (conv_atom3_with run3).
Abbreviation conv_stack3 := (conv_stack3_with run3).
Abbreviation conv_branches3 := (conv_branches3_with run3).
Abbreviation conv_args3 := (conv_args3_with run3).
Abbreviation conv_fix3 := (conv_fix3_with run3).
Abbreviation conv_cofix3 := (conv_cofix3_with run3).
Abbreviation conv_tys3 := (conv_tys3_with run3).
Abbreviation conv_funs3 := (conv_funs3_with run3).
Abbreviation conv3_mut := (conv3_with_mut run3).

(** A derivation for [run] is one for any weaker [run']. *)
Section Mono.
Context (run run' : side → state → heap → word → Prop)
  (Hrun : ∀ S σ h r, run S σ h r → run' S σ h r).

Lemma apply_fresh3_with_mono D S h vf k m h1 r :
  apply_fresh3_with run D S h vf k m h1 r → apply_fresh3_with run' D S h vf k m h1 r.
Proof. case=> h0 ws c h1' r' ? ? ? ? ? ? /Hrun ?. exact: af. Qed.

Lemma apply_whd3_with_mono D S h k d h1 r :
  apply_whd3_with run D S h k d h1 r → apply_whd3_with run' D S h k d h1 r.
Proof. case=> > /apply_fresh3_with_mono ?; by constructor. Qed.

Lemma apply_switch3_with_mono S h sw tc arg h1 r :
  apply_switch3_with run S h sw tc arg h1 r → apply_switch3_with run' S h sw tc arg h1 r.
Proof. case=> > ?; [move=> /Hrun ?; exact: as_tail|move=> ? /Hrun ?; exact: as_pop]. Qed.

Lemma mk_cofix_body3_with_mono D S h k fs ndef c h1 r :
  mk_cofix_body3_with run D S h k fs ndef c h1 r → mk_cofix_body3_with run' D S h k fs ndef c h1 r.
Proof.
  case=> h0 rels be bat bs h1' r' ? ? ? ? ? ? ? ? ? ? ? /Hrun ?.
  exact: (mcb _ _ _ _ _ _ _ h0 rels be bat bs).
Qed.

Lemma conv3_with_mono sort_conv D S1 S2 pb k h1 w1 h2 w2 :
  conv3_with run sort_conv D S1 S2 pb k h1 w1 h2 w2 →
  conv3_with run' sort_conv D S1 S2 pb k h1 w1 h2 w2.
Proof.
  move=> H; apply: (conv3_with_mut run sort_conv D S1 S2
    (λ pb k h1 w1 h2 w2 _, conv3_with run' sort_conv D S1 S2 pb k h1 w1 h2 w2)
    (λ pb k h1 d1 h2 d2 _, conv_whd3_with run' sort_conv D S1 S2 pb k h1 d1 h2 d2)
    (λ pb k h1 f1 h2 f2 _, conv_fun3_with run' sort_conv D S1 S2 pb k h1 f1 h2 f2)
    (λ pb k h1 a1 s1 h2 a2 s2 _, conv_atom3_with run' sort_conv D S1 S2 pb k h1 a1 s1 h2 a2 s2)
    (λ k h1 s1 h2 s2 _, conv_stack3_with run' sort_conv D S1 S2 k h1 s1 h2 s2)
    (λ k h1 sw1 tc1 h2 sw2 tc2 rt _, conv_branches3_with run' sort_conv D S1 S2 k h1 sw1 tc1 h2 sw2 tc2 rt)
    (λ k h1 ws1 h2 ws2 _, conv_args3_with run' sort_conv D S1 S2 k h1 ws1 h2 ws2)
    (λ k h1 f1 h2 f2 _, conv_fix3_with run' sort_conv D S1 S2 k h1 f1 h2 f2)
    (λ k h1 cf1 h2 cf2 _, conv_cofix3_with run' sort_conv D S1 S2 k h1 cf1 h2 cf2)
    (λ k t1 t2 _, conv_tys3_with run' sort_conv D S1 S2 k t1 t2)
    (λ k h1 fs1 h2 fs2 _, conv_funs3_with run' sort_conv D S1 S2 k h1 fs1 h2 fs2)) H.
  all: try by move=> *; econstructor; solve [eassumption
    | apply: apply_fresh3_with_mono; eassumption | apply: apply_whd3_with_mono; eassumption
    | apply: apply_switch3_with_mono; eassumption | apply: Hrun; eassumption].
  - move=> > R1 R2 E O F1 F2 M1 M2 _ T _ B.
    econstructor; [exact: R1|exact: R2|exact: E|exact: O| | |exact: M1|exact: M2|exact: T|exact: B].
    + eapply Forall2_impl; [exact: F1|]. move=> ? ?; exact: Hrun.
    + eapply Forall2_impl; [exact: F2|]. move=> ? ?; exact: Hrun.
  - move=> > R1 R2 C1 C2 E F1 F2 G1 G2 _ T _ B.
    econstructor; [exact: R1|exact: R2|exact: C1|exact: C2|exact: E| | | | |exact: T|exact: B].
    + eapply Forall2_impl; [exact: F1|]. move=> ? ?; exact: Hrun.
    + eapply Forall2_impl; [exact: F2|]. move=> ? ?; exact: Hrun.
    + eapply Forall2_impl; [exact: G1|]. move=> ? ? [c [? /mk_cofix_body3_with_mono ?]]; by exists c.
    + eapply Forall2_impl; [exact: G2|]. move=> ? ? [c [? /mk_cofix_body3_with_mono ?]]; by exists c.
Qed.
End Mono.
