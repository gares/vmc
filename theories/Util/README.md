# theories/Util: generic lemmas

Lemmas that mention no definition of the development: facts on lists,
integers and finite maps that neither Stdlib, MetaRocq.Utils nor stdpp
provides. Each file keeps to the libraries of the layers that use it: the
abstract machine (Machine/) uses Stdlib only, the memory-level model
(Repr/) has no MetaRocq. For an overview of all the layers, see
[README.theorems.md](../../README.theorems.md).

| File | Contents |
|---|---|
| [ListsStd.v](ListsStd.v) | Stdlib only: `F2map` (`Forall2_impl` as a transparent fixpoint, for nested recursions), `forallb_firstn`, `skipn_nth_error_cons`. |
| [Lists.v](Lists.v) | Stdlib and MetaRocq.Utils; exports `ListsStd.v`. Lists (`app_eq_r`, `list_len_ind`, `nil_or_snoc`, `map_eq_split`), `nth_error`/`firstn`/`skipn`/`map2` (`nth_error_set_nth`, `nth_error_map2`), `Forall` and `forallb` (`forallb_and_split`, `forallb_rev_app`), `Forall2` (`Forall2_firstn`, `Forall2_set`, `Forall2_of_nth`, `Forall2_build2`), `All`/`All2`/`All2i` (`All2_app_cons_inv`, `All2_split`, `All2_forallb_impl`, `All2_trip`, `All2_set`), `OnOne2` (`OnOne2_forallb`, `OnOne2_commute`), and the confluence of a relation with the diamond property (`diamond_strip`, `diamond_confl`, with an invariant: `diamond_confl_inv`). |
| [Arith.v](Arith.v) | Stdlib only. Bits of `Z` on the patterns `2 * k + 1` of immediates (`testbit_pat`, `lor_pat`, `shiftr_or1`, `int63_lor1`), masks (`land_hi_mask`), division and remainder bounds (`int63_quot_range`, `int63_rem_range`), `mod63_cases`; the readings of primitive integers (`uint63_bounded`, `sint63_uint63`: the signed reading from the unsigned one, `sint63_bounded`). |
| [StdppLists.v](StdppLists.v) | Stdlib and stdpp, no MetaRocq. `nth_error_lookup` (Stdlib's `nth_error` is stdpp's `!!`), lists (`lookup_total_nth`, `insert_take_app`, `drop_app_cons_len`, `nodup_final`), `Forall2` (`Forall2_drop_le`, `Forall2_tr`), finite maps (`map_filter_inter`, `insert_fresh_subseteq`) and their fresh keys (`fresh_key`, `fresh_keys`). |
