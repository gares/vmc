# Handoff: L1 -> L2 compiler simulation (M1)

Branch `worktree-agent-a4504edf7825156c5`. Files: `theories/Compile/SimEmit.v`,
`SimCompile.v`, `Sim.v`. Build: `opam exec --switch=. -- dune build --root . theories/Compile/Sim.vo`.

## Proved (no Admitted)

**SimEmit.v** (emission layer, every sentence < 0.6 s):
- `placed c gd lpos q its`: items placed from word `q`, labels via `lpos`, slots via `gd`
  (`Slot r` = some id with `fetch = Z.of_nat id` and `nth_error gd id = Some (value_of_reloc r)`).
  `placed_app`, `isize`.
- `step1` (one window of `emit`), `emit_S`, `need`/`emit_fuel`, **`emit_code_step`**:
  `emit_code l = (step1 l).1 ++ emit_code (step1 l).2`.
- `step1_cases`, `step1_window` (non-head elements of a window are `fusable`, or the
  window is `[Kpop n; Kjump]`), `window_inv`.
- `regs` (sp, accu, env, extra), `regs_of`, `at_pc`, `set_accu`, `set_sp`, `sexec1`/`sexec`
  (Kpush, Kacc, Kenvacc, Kconst immediate, Kpop), `pushes`, `straight`, `regs_eq`.
- Decoding: `decode_instr` (all non-label instructions via `dinstr`, under `instr_ok`),
  `decode_switch` (with jump-table facts), `decode_msb`, window decoders
  `decode_pushacc_win`, `decode_pushenvacc_win`, `decode_pushconst_win`.
- `sexec_rep_acc` / `sexec_rep_envacc` (PUSHACCMANY / PUSHENVACCMANY semantics),
  `sl_exec` (a straight-line window runs as one machine step).
- `matchk k t s R` (Section Match): `s` at the start of a window of `pre ++ k`, `pre`
  straight, a proper prefix of the window, `pushes pre <= t + 1`, `sexec pre (regs_of s) = R`
  up to accu when `is_accu_dead k`.
  Lemmas: `matchk_at`, `matchk_mono`, **`advance`** (one straight instruction; needs
  `t <= n` for `Kacc n`; new t is `S t` after Kpush), `matchk_pre_nil`, **`matchk_ctrl`**
  (control instruction: `s = at_pc (Cpos q) R`, `placed q (emit_instr i ++ emit_code k)`),
  `matchk_label`, `matchk_jump` (RETURN n, possibly fused with Kpop), `matchk_pushfields`
  (PUSHFIELDS and the GETFIELD0 + virtual Kpush rule), `accu_dead_window`,
  **`placed_label`**: `placed q (emit_code (A ++ Klabel l :: B)) -> placed (lpos l) (emit_code (Klabel l :: B))`.

**SimCompile.v** (static compiler facts; the five lemmas at the end were proved by a helper
agent, commit ba56b8c): `wf_lam` (side conditions incl. scoping), `lambda_ind'`, `mono`
/`st_le`/`fv_ok`/`compile_lam_mono`, `bind_inv` (`bind` is `simpl never`), `args_loop` +
`comp_args_loop`, `compile_lam_case` (Lcase body with top-level `alloc_labels`,
`const_loop`, `block_loop`, proved by reflexivity), `dd`=`discard_dead_code`, `sfx`,
`make_branch_spec`, `ret_drop`, `compile_lam_sfx`, `compile_lam_scope` (`fv_in`),
`compile_lam_head` (`entry_instr`), `const_loop_spec`, `block_loop_spec`.

**Sim.v**: `eval_ok` (= `L.eval` + premise `#|ids| = #|vs|` in the block-match rule;
deviation, the user wanted this derived from typing; not done), `eval_ok_eval`,
`prefix`, Section Rel: `Placed`, `fun_code`, `vrel`/`arel` (mutual, nested Forall2;
compiles), `env_rel`, `cenv_ok`. Nothing about the simulation itself is proved yet.

## Open: the simulation (all in Sim.v, to write)

Planned definitions (Section with `ge c gd lpos ak`):
- `entry w args stk := mkState (code ptr of w, Caccumulate otherwise) (map SVal args ++ stk) w w (#|args| - 1)`.
- `norm s s'`: if `decode c (st_pc s)` is `Irestart` or `Iaccumulate` then one step, else `s' = s`.
- `done_ret w extras ra e x rest s'`: `extras = []` -> `s' = mkState ra rest w e x`;
  otherwise `norm (entry w extras (frame ra e x ++ rest)) s'`.
- `stack_shape k R extras ra e x rest`: `r_sp R = L ++ map SVal extras ++ frame ra e x ++ rest`,
  `#|L| = k`, `r_extra R = #|extras|`.
- `Post cont t v s R`: if `ret_drop cont = Some k` then for every stack_shape, `exists w s',
  star s s' /\ vrel v w /\ done_ret ...`; else `exists w s', star s s' /\ vrel v w /\
  matchk cont t s' (set_accu R w)`.
- Motives for `eval_ok_mut`:
  - eval: `forall r sz cont code st st' FV t s R, wf_lam #|ρ| e -> compile_lam ge r e sz cont st = (code, st') -> fv_ok st -> prefix (rev (fv_rev (cs_fv st'))) FV -> (forall seg, In seg (cs_funs st') -> Placed seg) -> cenv_ok r sz t -> matchk code t s R -> env_rel ρ r sz FV R -> Post cont t v s R`.
  - args: over `args_loop (compile_lam ge r) base i ls c0`, first executed arg (the last)
    at depth `base - (i + #|ls| - 1)`; result: accu = first value, sp = rest values ++ sp,
    at `matchk (if i =? 0 then c0 else Kpush :: c0) (t + #|ls| - 1)`.
  - apply: `vrel f wf -> Forall2 vrel vs ws -> norm (entry wf (ws ++ extras) (frame ra e x ++ rest)) s -> exists w s', star s s' /\ vrel v w /\ done_ret w extras ra e x rest s'`.
    (Extras need not be related.) This normalised form makes partial application and
    over-application compose without a merging lemma: e.g. APPTERM of a partial
    closure reaches exactly the RESTART-normalised entry state.
- Needed helpers: `ret_exec` (induction on cont: Klabel / Kpop via `advance` / Kreturn via
  `matchk_ctrl` / Kjump via `matchk_jump`), `norm_exists` from `vrel` (full closure: GRAB
  for arity >= 2, else ENSURESTACKCAPACITY or the body's first instruction, use
  `compile_lam_head`+`decode_instr`; partial: RESTART at `lpos lbl - 1` from `Placed (add_grab ...)`;
  accumulator: ACCUMULATE), `finish` (matchk cont + vrel -> Post), a `var` lemma
  (pos_rel: stack var via `cenv_ok`/`env_rel`, free var via `find_rev`; position = `size`
  = `#|fv_rev|` by `fv_ok`), env_rel shifting under pushes/frames/fields, a body-entry
  lemma (GRAB n-1 then ensure_stack_capacity then `matchk body 0` with `comp_env_fun n`).
- Lcase: unfold with `compile_lam_case`, invert binds, use `make_branch_spec` (Return k:
  branches at sz with `Kreturn k`; Branch l: PUSH_RETADDR, branches at sz+3 with Kjump,
  return to `lpos l`), `const_loop_spec`/`block_loop_spec` to locate each branch
  (`placed_label` from the SWITCH position), `decode_switch` (needs wf: < 245 blocks,
  < 2^24 constants), `decode_msb` for the accumulator branch (saved stack from
  `env_rel` positions; tail iff Return).
- Corollaries not started: `compile_program` (needs `to_memory`/`assemble` give `placed`
  for every segment with `lpos := assoc_label`, label uniqueness from the label counter);
  L2 safety (reaching STOP + `step_rel_det`).

## Pitfalls (tactics)
- `simpl`/`/=` mangles Z sums like `1 + x` into matches: use `cbn [..]`, or
  `Local Arguments op Z.add Z.sub : simpl never` (done in SimEmit's Decode section).
- `rw H` may clear H. Intro-pattern branching after `//=` is fragile. No Ltac definitions
  inside proofs. `apply bind_inv in H as [a [st1 [E1 E2]]]` instead of `/bind_inv`;
  `[= <- <- _]` for injection through `ret`. `case: x` fails if IHs mention x: generalize
  or `destruct`. No functional extensionality.

## Do not change
Definitions in Machine/, Compile/{Bytecodes,Bytegen,Emit}.v, Lambda/. Statements of the
SimEmit/SimCompile lemmas are relied on; `vrel` shape is part of the design (partial
closures at `lpos lbl - 1` with the full closure as field 2; switch atoms relate the
saved stack and env to ρ).
