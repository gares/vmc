(** Extraction of the word-level conversion checker
    (theories/Test/ConvL3Check.v) for the differential test of [conv3]
    against Rocq's [Vconv] (tools/difftest/conv3/README.md). Only
    [ExtrOcamlBasic] is used: [nat], [Z] and [positive] stay inductives, so
    the extracted code computes what the Rocq definitions compute. *)

From Stdlib Require Import Extraction ExtrOcamlBasic.
From VMC.Test Require Import ConvL3Check.

Extraction Language OCaml.

Extraction "vmc_conv3_model.ml" cv whd_val_c closure_arity3_c read_switch_c read_annot_c
  read_fix_c fix_env_c read_cofix_c current_cofix_c kind_of_closure_c dec_inst_c sort_c mk_sideops.
