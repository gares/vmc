# theories/Test: checkers for testing

This directory contains versions of the models that can be executed, used by
the differential tests in `scripts/`, and theorems applied to concrete
programs. The main theorems do not use them.

| File | Contents |
|---|---|
| [ConvL3Check.v](ConvL3Check.v) | A checker that can be executed and that follows the rules of `conv3` ([../Refine/ConvL3.v](../Refine/ConvL3.v)) one by one, for a conversion problem `pb`. The script `scripts/conv3diff.sh` uses it. |
| [ConvL3Run.v](ConvL3Run.v) | Runs this checker in Rocq on two concrete heaps (`conv3_run`): the re-entries into the interpreter are computed by the memory-level machine as a function ([../Refine/Exec.v](../Refine/Exec.v)). `conv3_run_sound`: if it answers yes, then `conv3` holds. |
| [LoadTest.v](LoadTest.v) | `Load.load_run` ([../Refine/Load.v](../Refine/Load.v)) applied to compiled programs whose global data hold a fixpoint (`Vinfix`), the value of a linked constant: a closed program, one blocked on a free variable, and a longer one (`returns`). Also a match stuck in non-tail position, whose branches run and return through the fragment `POP n; STOP` at `popstop_pos` (`p_switch_popstop`), and the stack checks on its image, with and without `MAKEACCU` fragments (`p_switch_stack`). |
| [SetUniv.v](SetUniv.v) | `set_levels`: a quoted environment with `Set` in place of its universe levels. The environment that MetaRocq quotes for a program with template-polymorphic types (`list`, `prod`) is not well formed in general; this one is meant to be, for a program whose data are in `Set`. |
| [TopApplicable.v](TopApplicable.v) | The hypotheses of the main theorem ([../Main/Top.v](../Main/Top.v)) hold of real programs quoted from Rocq by MetaRocq. `Ring.ring_sound`: the normalisation and comparison of two polynomials by the code of the `ring` tactic, against `true`. `Fix.fix_sound`: two constants whose values are different fixpoints, compared under their binders, with `MAKEACCU` and stuck matches (`test_needs_makeaccu`: the test fails without the fragment). `FourColor.cf001_sound`: the reducibility check of one configuration of the Four Color Theorem (`coq-fourcolor`), against `true`. Only `wf Σ` and `eta_inv Σ` are left as hypotheses. |
| [SafeApplicable.v](SafeApplicable.v) | The precondition of the C loop, `vm_safe_co`, holds of the six programs of `TopApplicable.v`, two for each theorem (`Ring.safe1`, `Ring.safe2`, and the same for `Fix` and `FourColor`), on the loaded states from which its runs `ran1` and `ran2` start. Only `wf Σ` is left as a hypothesis. |
| [WfCheck.v](WfCheck.v) | A test of the hypothesis `wf Σ` of these theorems: the declarations of each environment, with the universe levels and the constraints that it declares, are sent back to Rocq's kernel, which accepts them all (`Ring.accepted`, `Fix.accepted`, `FourColor.accepted`). The environments of `Fix` and `FourColor` are rejected as MetaRocq quotes them, without `set_levels`. |
