# Handoff: fixpoints (M2 box "fix/cofix", Rocq layers L1, compiler, L2)

Branches `fix-cofix`, then `fix-grab` (signed GRAB, conversion of fixpoints). Status:
fixpoints DONE in L1, compiler and L2, through the L1→L2 simulation, the converse
simulation, the stack check and the main theorems (statements unchanged, `Print Assumptions`
unchanged, no `Admitted`), including bodies with a let-in before or between their lambdas
(`GRAB -1`); conversion of fixpoints (vconv's `conv_fix`, `Zfix`) ported and proved sound.
NOT done: cofixpoints (all layers), machine-backed re-entries of `conv_fix` (ConvM: needs
MAKEACCU in L2), L3/L4 (Model.v handlers, refinement, C).
PLAN.md box left open. Target: Rocq 9.3.1 (backport PR rocq-prover/rocq#23012).

## Upstream versions
- genlambda: 9.3.0/9.3.1 translation of `Fix` (bodies NOT eta-expanded; master's #22661 /
  commit 2efdc9b62 is 9.4 only and is not mirrored).
- vmbytegen: 9.3.0/9.3.1 `add_grabrec` (`if arity = 1 && rec_arg < arity then … else …`),
  including `GRAB -1` for an arity-0 body (branch `fix-grab`: `Kgrab` has a `Z` operand).
- vm.ml: the fixpoint re-entries of conversion (`apply_whd`, `apply_stack` on `Vfix`/`Zfix`)
  use `fix_self` in 9.3.1 (#22652; 9.3.0's `fix_env` entered a mutual block at its last
  function, a proof of False). Not modelled yet (fixpoints are not compared); model them with
  `fix_self` when conversion of fixpoints is ported. #22869 (`mk_cofix_body`) is for cofix.
- C: #22793 (large blocks in GRAB/GRABREC/CLOSURE/CLOSUREREC/CLOSURECOFIX) is in 9.3.1 (backported
  by PR #23012 at the pinned commit) and 9.4: upstream code, not a deviation. L2 ignores allocation
  paths.

## Constructs and semantics
- Syntax.v: `lfixdef` (`lf_rarg`, `lf_type`, `lf_body`), `Lfix init defs`; `lift_lam` and
  `decompose_Llam` moved here.
- Eval.v: `Vfix ρ defs i args`, `Afix acc ρ defs i args`, `fix_vals`, `fix_env`,
  `is_ctor_value`; rules `eval_fix`, `apply_fix_partial`, `apply_fix_accu`,
  `apply_fix_exact`, `apply_fix_grab`, `apply_fix_over` (GRABREC then GRAB, inlined: no
  intermediate closure, so that the simulation follows the machine). The body is taken as
  `decompose_Llam (lf_body d) = (ids, b)`: a body with a let-in before its first lambda has
  `ids = []` and is always over-applied (its value applied to all the arguments).
- Deviation: L1 unfolds only on `is_ctor_value` (VM: any non-`Is_accu`); `SimBack.wrong` has
  `wap_fix_rarg` for the stuck case.
- Translate.v: `tFix` via `lambda_of_fixdefs` (`lot_tFix`, `ls_fix`). Otr.v: `o_fix`,
  `otr_defs`, `otr_Lfix_inv`. Denote.v: `den_fix`, `da_fix`, `fix_unfold_red`,
  `eval_sound_wt` with the fixpoint cases. OptimizeCorrect.v: passes with `Lfix`; `lot_otr`
  (by induction on the size of the term) and `eval_sound` moved here (`lift_otr`).
- Conv.v/ConvLift.v/ConvFun.v: lifting, renaming, arities, determinism with fixpoints;
  `conv_val` has no rule for `Vfix`/`Afix` (never convertible); `eval_fun`/`apply_fun`
  mirror the rules; `conv_*_fun` give `None` on two fixpoints (`Some false` against an
  integer/block/accumulator, as vconv raises `NotConvertible`); a fixpoint against a closure
  goes through eta (`apply_whd`).

## Compiler and L2
- Bytecodes.v: `Koffsetclosure`, `Kgrabrec`, `Kclosurerec`. Bytegen.v: `comp_env.pos_rec`,
  `comp_env_fix_type`, `comp_env_fix`, `add_grabrec`, `Lfix` case. Emit.v: CLOSUREREC (label
  tables relative to their first word), GRABREC, (PUSH)OFFSETCLOSURE*.
- `wf_lam` (SimCompile.v): `init < #|defs|`, types and bodies well scoped; any body shape
  (branch `fix-grab`: bodies with a let-in before or between the lambdas, `GRAB -1` /
  `GRAB 0` after GRABREC, are covered; `wf_lam_decompose`).
- Signed GRAB (branch `fix-grab`): `Kgrab (n : Z)`, emitted as the word `n`; L2's decode reads
  it signed (`grab_instr`): `Igrab n` (unchanged) for `n >= 0`, NEW constructor `Igrabneg n`
  for the operand `-n` (`SR_grabneg`: `rocq_extra_args + n`, as rocq_interp.c's GRAB with
  `required < 0`); L3's `h_grab_enough` already covers it (Refine/Sim.v, Progress.v adapted).
  Sim.v: `body_at` is a disjunction (arity 1 without GRAB, or RESTART; GRAB
  `grab_instr (N - 1)`), `fun_enter`/`call_body`/`body_pre` take `args <> []`,
  `fix_unfold_entry` gives the GRABREC step (`step_rel`), `fix_layout` no longer gives
  `rarg < #|ids|`; SimBack: `wap_fix_nolam` removed, `back_apply`/`back_apply_fix` take the
  lower level (an over-applied fixpoint's rest may be all its arguments).
- Values.v: `Vinfix cps env i`, `Vcodes`, `infix_tag`, `rec_field`. Machine.v:
  `offset_closure`, `closure_ofs`, `is_accu`, `fetch_labels`, `Iclosurerec`, `Igrabrec`,
  `Ioffsetclosure`, `Ipushoffsetclosure` (`SR_closurerec`, `SR_grabrec`, `SR_grabrec_accu`,
  `SR_grabrec_partial`, `SR_offsetclosure`, `SR_pushoffsetclosure`); `code_val` of `Vinfix`.
- Static: `compile_lam_fix(_inv,_spec)`, `fix_type_loop_spec`, `fix_body_loop_spec`,
  `rec_ok`, `decode_closurerec`. Sim.v: `vr_fix`, `vr_fix_partial`, `vr_fix_grab`, `ar_fix`,
  `rec_rel`, `body_at`/`env_at`/`fenv`, `fix_entry`, `fix_unfold_entry`, `grabrec_*`,
  `sim_fix`, `sim_apply_fix_*`. Statement changes of Sim.v's helpers are listed in the commit
  history (8722e62) and PLAN.md; `sim`, `P_*`, `Post`, `norm`, `done_ret` unchanged.
- StackCheck.v: `need_ok`/`need_at` cases, `v_ok` on `Vinfix` (every code pointer an entry),
  `offset_closure_ok`; StackTests `fix_ok`. SimBack.v/Halting.v, Main/*.v re-proved.
- Tests: Machine/Tests.v §13, Compile/Tests.v §19-20, difftest corpus `Fix.v` (44 EXACT).

## What L3/L4 need (later job)
- Model.v: a representation of interior pointers: `repr_val` for `Vinfix cps env i` (a
  pointer to field `3i` of one `Closure_tag` block of size `3n + #|env|`, with `Infix_tag`
  headers `Make_header(3i, Infix_tag, _)` at fields `3i - 1`, code pointers at `3i`, info
  words `Val_int((n - i) * 3 - 1)` at `3i + 1`), `Vcodes` (Abstract_tag block of raw code
  pointers), `field`/`Tag_val` on interior pointers (`Infix_offset_val`), and the GC glue
  (GC.v) for interior pointers (the collector moves the whole block).
- L3 handlers: CLOSUREREC (two allocations: type vector, block; `nfuncs * 3 + nvars` words;
  with #22793: `caml_alloc_shr` + `caml_initialize` above `Max_young_wosize`), GRABREC (three
  cases; partial closure `num_args + 3` words, the fixpoint closure `rec_pos + 3`, the atom
  (2 words, `ATOM_FIX_TAG`), the accumulator `3 + extra - rec_pos` words, already split
  small/shr upstream), OFFSETCLOSURE0/1/n and PUSHOFFSETCLOSURE0/1/n (pointer arithmetic
  inside the block: `rocq_env - 3n words`), refinement in Refine/ (`handler_*_refine`), and
  remove the `False` cases of `l2_instr` (Refine/Progress.v), adding the C-only `c_ok`
  conditions (e.g. `nfuncs * 3 + nvars < 2^31`, `start < nfuncs`, labels in the code).
- C (RefinedC): `step_CLOSUREREC`, `step_GRABREC`, `step_OFFSETCLOSURE*` with #22793 rows in
  `c/DISCREPANCIES.md` (9.3.1's own code, not `upstream-fix`), interior-pointer arithmetic (Caesium
  pointer offsets inside one allocation; `Infix_offset_val`), the `Make_header` write.
- Cofix (all layers): CLOSURECOFIX builds a cyclic structure (accumulators pointing to
  closures pointing back to them) and forcing (MAKESWITCHBLOCK's `ATOM_COFIX_TAG` case,
  `cont_cofix` with SETFIELD) mutates the accumulator in place (memoisation). L2's values are
  finite trees without sharing: modelling cofix needs either a heap in L2 or a knot
  representation (block + index, as `Vinfix`) with the forced value as an explicit state
  (a user decision on the L2 model). L1 can model cofix as lazily forced accumulators.

## Checks (at the commit of this note)
- `dune build --root . theories` under `ulimit -v 16000000`: OK; no `Admitted`.
- `scripts/rocq-timing.sh` on every changed file (helpers): no WARNING (> 2 s).
- Memory: Sim.v peaks at ~1.1 GB; a `rw ?(_ : eq)` after a multi-goal `apply:` once ran away
  to 42 GB (fixed): build under a memory cap.

## Conversion of fixpoints: soundness (branch `fix-conv-sound`)
- Conv.v, term level: frame `F_fix f args` (the recursive argument of the fixpoint `f` after
  `args`; `fill_frame` is `mkApps f (args ++ [t])`, `zip_fix` rewrites it as `F_app` frames),
  `hole_rec` (the hole of an `F_fix` frame is the recursive argument: a sort there is ill
  typed, `wf_fixpoint_spine`, so `wt_zip_sort` still holds), `stack_den`'s `sd_fix` (from
  `da_fix`, with `#|args| = lf_rarg d`), `stack_ok` on `Zfix` (`ok k (Vfix ...)`).
- `vm_inv`: `spine_conv` has `sc_fix m1 m2 i` (types pairwise `=η`, `tFix m1 i =η tFix m2 i`:
  what the VM has checked once `conv_fix` succeeds); `frame_rel` is `True` on frames of
  different kinds (never compared: `compare_stack`) and on `F_fix`; new field
  `inv_fix Γ m1 m2 i1 i2 ts1 ts2 o1 o2 : R Γ (zip (tFix m1 i1) (map F_app ts1 ++ o1)) (zip
  (tFix m2 i2) (map F_app ts2 ++ o2)) -> fix_rel R Γ m1 m2`, with `fix_rel`: (same length ->)
  types related, and once they are `=η`, equal binder relevances and bodies related in
  `Γ ,,, fix_context m1`. The arguments of an applied or stuck fixpoint come from `inv_frame`
  below the `sc_fix` head (`args_sound`).
- Proof: `sound_fix` (statement for `conv_fix`), `fix_sound` (types by `eval_den` + `P_val`;
  bodies by `fix_body_den`, arity > 0 from `can_peel`; `convSpecη_Fix` after
  `conv_rename_defs`), `fix_app_sound` (`cw_fix`), `stack_fix_sound` (`cs_fix`),
  `whd_accu_den` for `Afix`. `conv_val_sound`, `conv_term_sound` unchanged.
- VmInv.v: `R_vm_fix` (`inversion_Fix`, `ctx_eta_fix`, `convSpecη_lift0`, `em_relevance`):
  no new hypothesis; `R_vm_vm_inv` unchanged. `eta_meta`'s `em_frame_app`/`em_frame_case`
  now take both frames of the same kind (weaker: no `exists f2 = ...`); `em_frame_app_of_inv`,
  `em_frame_case_head`, `em_frame_case_of_inv` adapted; `spine_types` has the `sc_fix` case.
  Main/ConvM theorems unchanged; `Print Assumptions` unchanged (MetaRocq's base).

## Conversion of fixpoints: port and difftest (branch `fix-grab`)
- Conv.v Port: `Zfix ρ defs i args` zipper (`whd_accu` decomposes `Afix`), `cw_fix`,
  `cs_fix`, mutual `conv_fix` (`cfix`: same `map lf_rarg`, same `i` via the rules, types
  `eval`ed in `ρ` and compared at `k`, `fix_bodies k ρ defs` compared at `k + #|defs|`).
  `fix_body_val` takes `decompose_Llam`: an arity-0 body (GRAB -1) is a closure of arity 0,
  no derivation (Rocq: anomaly, below).
- ConvFun.v: `conv_fix_fun`, `check_fix_fun`, `eval_types_fun`, Vfix/Zfix cases in the
  order of vconv.ml; `conv_fun_sound_all` has a `conv_fix` clause.
- ConvM.v: unchanged relation (no fixpoint rule in `conv_val_with`); documented gap: the
  `mk_fix_body` bodies run MAKEACCU code (not in L2), the types run in the block environment.
- Finding: Rocq 9.3.0 and 9.3.1 (pin 4ae830a) anomaly `Assertion failed` (kernel/vm.ml:79, `decompose_vfun2`) when
  VM-converting two different fixpoints whose bodies start with a let-in (arity 0);
  reproducer: tools/difftest/conv/FixPairs.v `fix_let_before` (KNOWN). MetaRocq's
  `wf_fixpoint` (`isLambda`) rejects such bodies, the kernel accepts them.
- convdiff: FixPairs 24 pairs (23 AGREE, 1 KNOWN), ConvPairs 85 (80 AGREE, 3 KNOWN #22760,
  2 SKIP), 0 DISAGREE. difftest: Fix.v 44 EXACT; whole corpus 174 terms, 0 DIFF.
