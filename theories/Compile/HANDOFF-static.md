# Handoff: static compiler lemmas (theories/Compile/SimCompile.v)

Status: DONE. All five lemmas of Section Static are proved (Qed), no
Admitted left in SimCompile.v, Print Assumptions: closed under the global
context, scripts/rocq-timing.sh reports no sentence over 2 s.
Work commit: ba56b8c "Prove static compiler lemmas" (on 50cf3e8).

Proved: compile_lam_sfx, compile_lam_scope, compile_lam_head,
const_loop_spec, block_loop_spec. Open lemmas: none. Statements unchanged.

Helper definitions/lemmas added (Section Static):
- Local Ltac binv H: bind_inv + destruct pairs + cbv beta iota zeta in H.
- sfx: sfx_cons_dd, add_pop_sfx, code_makeblock_sfx, const_loop_sfx,
  block_loop_sfx.
- scope: keep_fv, pres Q, Pfv B; keep_* lemmas (bind, ret,
  set_max_stack_size, get_max, set_max, new_label, push_fun, label_code,
  make_branch_2, make_branch, in_new_function, alloc_labels,
  code_makeblock), Local Ltac keep_tac, in_new_function_inv, pres_keep,
  pres_bind, pres_bind_inv, pos_rel_pres, compile_fv_pres, pres_args_loop,
  pres_const_loop, pres_block_loop, compile_lam_pres (main induction;
  compile_lam_scope is a corollary).
- head: head_ok, pos_rel_entry, compile_fv_head, args_loop_head.
- loops: length_set_nth, nth_error_set_nth_eq, nth_error_set_nth_neq,
  dd_add_pop.

Fragility: the Lcase cases of compile_lam_sfx / compile_lam_head invert the
whole bind chain with binv and use auto-generated names (E10, E11, E12, E15,
E16); they shift if the Lcase body of compile_lam changes.

Pitfalls met: st_le_trans takes its states explicitly (use
`st_le_trans _ _ _ H1 H2`); `have ... .` followed by `-` bullets clashes
with an enclosing `-` bullet; `/=` on the Lcase goal unfolds compile_lam,
so rewrite with compile_lam_case before simplifying hypotheses.
