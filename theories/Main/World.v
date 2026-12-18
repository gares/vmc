(** * Worlds, stores and location maps

    The L1–L2 relation of Compile/Sim.v is indexed by a world [W], which
    says what each cell of the L2 store denotes (a cofixpoint); the store
    [sto] of a state satisfies the invariant [store_invW W sto]. The
    L2–L3 relation of Refine/Repr.v is indexed by a location map [m],
    from the cells of the L2 store to memory blocks, with the invariant
    [Repr.store_inv m h sto] on the heap [h].

    A run of the machine allocates cells (CLOSURECOFIX, ACCUMULATE on a
    cofixpoint accumulator) and writes into them (SETFIELD, the
    memoisation of a forced cofixpoint): the world grows ([wle]), the
    store and the map change. The statements of this directory about a
    run therefore take a world, a store and a map for the initial state
    and give new ones for the final state. A [snap] packs the three: it
    is what a memory word must come with to be read as a value of the
    lambda language (Main/ConvL3Read.v: [rreads]).

    Nothing relates the snapshot before a run to the one after it, apart
    from [wle] on the worlds: a value read before the run is still read
    in the heap and the snapshot from before the run. The conversion test
    on memory words (Refine/ConvL3.v) works in the same way: each value
    it compares comes with the heap it was read from. *)

From Stdlib Require Import List.
From VMC.Machine Require Import Values.
From VMC.Compile Require Sim.
From VMC.Repr Require Model.
From VMC.Refine Require Repr.
From stdpp Require gmap.
Import ListNotations.

Record snap := mk_snap {
  sn_W : Sim.world;        (* what the cells denote *)
  sn_sto : store;          (* the cells of L2 *)
  sn_m : Repr.locmap }.    (* the memory block of each cell *)

(** The snapshot of a machine that has no cell. *)
Definition snap0 : snap := mk_snap [] [] Repr.no_cells.

(** The heap of the memory model. *)
Abbreviation mheap := (stdpp.gmap.gmap VMC.Repr.Model.blk VMC.Repr.Model.block).
