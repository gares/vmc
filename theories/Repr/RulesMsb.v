(** * Lithium rules and tactics for MAKESWITCHBLOCK (c/src/vm_ext.c, step_MAKESWITCHBLOCK) *)
From refinedc.typing Require Import typing.
From VMC.Machine Require Import Opcodes.
From VMC.Repr Require Import Model ModelSlice ModelExt ModelExt2 ModelY ModelSwitch Types Rules RulesStack
  RulesSlice RulesClosure RulesExt RulesExt2.
Local Open Scope Z_scope.
