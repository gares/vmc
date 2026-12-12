(** * Preconditions of the slice handlers GRAB, CLOSURE, SWITCH, ACCUMULATE
    and MAKEBLOCK, derived from the L3 handler relation ([Repr/Model.v]) *)
From Stdlib Require Import ssreflect.
From stdpp Require Import base list gmap.
From VMC.Machine Require Import Opcodes.
From VMC.Repr Require Import Model.
Local Open Scope Z_scope.
