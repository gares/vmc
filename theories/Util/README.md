# theories/Util: generic lemmas

Lemmas and data structures that mention no definition of the development: facts on lists,
integers, finite maps and PCUIC terms that neither Stdlib, MetaRocq nor
stdpp provides. Each file keeps to the libraries of the layers that use it: the
abstract machine (Machine/) uses Stdlib only, the memory-level model
(Repr/) has no MetaRocq. For an overview of all the layers, see
[README.theorems.md](../../README.theorems.md).

| File | Contents |
|---|---|
| [ListsStd.v](ListsStd.v) | Stdlib only: `F2map` (`Forall2_impl` as a transparent fixpoint, for nested recursions), `forallb_firstn`, `skipn_nth_error_cons`. |
| [Lists.v](Lists.v) | Stdlib and MetaRocq.Utils; exports `ListsStd.v`. Lists (`app_eq_r`, `list_len_ind`, `nil_or_snoc`, `map_eq_split`, `prefix_refl` on MetaRocq's `is_prefix`), `nth_error`/`firstn`/`skipn`/`map2` (`nth_error_set_nth`, `nth_error_map2`), `Forall` and `forallb` (`forallb_and_split`, `forallb_rev_app`), `Forall2` (`opt_list_map_Forall2` on `map_option_out`, `Forall2_firstn`, `Forall2_set`, `Forall2_of_nth`, `Forall2_build2`), `All`/`All2`/`All2i` (`All2_app_cons_inv`, `All2_split`, `All2_forallb_impl`, `All2_trip`, `All2_set`), `OnOne2` (`OnOne2_forallb`, `OnOne2_commute`), and the confluence of a relation with the diamond property (`diamond_strip`, `diamond_confl`, with an invariant: `diamond_confl_inv`). |
| [Pcuic.v](Pcuic.v) | Stdlib, MetaRocq.Utils and MetaRocq's PCUIC; imports `Lists.v`. Lifting, renaming and instantiation (`liftn_inst`, `inst_up_lift0`, `subst10_inst_up`, `rename_cancel`, `lift_inj`, `lift_subst_pred`), shapes of applications (`mkApps_tConst_inj`, `tApp_mkApps_tConst`, `lift_mkApps_tConst_inv`, `lift_mkApps_tConst_inv_args`, `mkApps_fix_const`), scoping (`is_open_term_closedn`, `is_open_term_length`, `is_open_term_app`, `is_open_term_snoc_shiftnP`, `closed_vass`, `open_prod_inv`), `All2_red_refl`, `size_pos`, `size_fill_hole`, `lookup_constructor_inductive`, `nth_map_arity`, and `sprop_ctx`: `n` assumptions of type `SProp`. |
| [Arith.v](Arith.v) | Stdlib only. Bits of `Z` on the patterns `2 * k + 1` of immediates (`testbit_pat`, `lor_pat`, `shiftr_or1`, `int63_lor1`), masks (`land_hi_mask`), division and remainder bounds (`int63_quot_range`, `int63_rem_range`), `mod63_cases`; the readings of primitive integers (`uint63_bounded`, `sint63_uint63`: the signed reading from the unsigned one, `sint63_bounded`). |
| [WriteOnceArray.v](WriteOnceArray.v) | Stdlib only. Arrays filled from the first cell to the last, each cell written once, as a monad that hides the array: the interface `WRITER` (`push`, `length`, `read`, `run`; `implements` relates a program to a function on lists, `run_ok` gives the result of `run`), its implementation `Writer` on the primitive arrays of the module `Cells`, and the example `write_list` (`run_write_list`). [tools/writeonce/](../../tools/writeonce/README.md) extracts it to a mutable array. |
| [StdppLists.v](StdppLists.v) | Stdlib and stdpp, no MetaRocq. `nth_error_lookup` (Stdlib's `nth_error` is stdpp's `!!`), lists (`lookup_total_nth`, `insert_take_app`, `drop_app_cons_len`, `nodup_final`), `Forall2` (`Forall2_drop_le`, `Forall2_tr`), finite maps (`map_filter_inter`, `insert_fresh_subseteq`) and their fresh keys (`fresh_key`, `fresh_keys`). |
