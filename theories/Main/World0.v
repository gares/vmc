(** * The empty world

    The L1–L2 relation of Compile/Sim.v is indexed by a world, which
    says what the cells of the L2 store denote (the cofixpoints). The
    theorems of this directory do not cover cofixpoints yet: the L2 runs
    they refine never allocate a cell. The files of this
    directory therefore work in the empty world and the empty store, and
    use the relations of Sim.v at the empty world under their former
    names.

    The L2–L3 relation of Refine/Repr.v is indexed in the same way by a
    location map, from the cells of the L2 store to memory blocks: here
    it is the empty map [Repr.no_cells] (written explicitly in the
    statements). Refine/ and Repr/ have the cofixpoint handlers
    (Repr/ModelCofix.v) and their refinement for any store and map
    (Refine/SimCofix.v); the theorems of this directory are still stated
    for the runs that allocate no cell. *)

From Stdlib Require Import List.
From VMC.Compile Require Sim.
Import ListNotations.

Notation vrel ge c gd lpos ak sl := (Sim.vrelW ge c gd lpos ak sl []) (only parsing).
Notation arel ge c gd lpos ak sl := (Sim.arelW ge c gd lpos ak sl []) (only parsing).
Notation const_slots ge c gd lpos ak sl G :=
  (Sim.const_slotsW ge c gd lpos ak sl G []) (only parsing).
Notation env_rel ge c gd lpos ak sl := (Sim.env_relW ge c gd lpos ak sl []) (only parsing).
Notation rec_rel ge c gd lpos ak sl := (Sim.rec_relW ge c gd lpos ak sl []) (only parsing).
Notation entry a w args stk := (Sim.entry a w args stk []) (only parsing).
