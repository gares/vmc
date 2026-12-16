# theories/Main: composition and the main theorems

The proofs that put the layers together: from a run of the verified C loop
back to PCUIC, for one term and for the conversion test. The main theorems
and how they differ are described in
[README.theorems.md](../../README.theorems.md).

| File | Contents |
|---|---|
| [Slice.v](Slice.v) | One term, from the C loop's postcondition to PCUIC (`slice_theorem_full`). |
| [SliceSafe.v](SliceSafe.v) | The C loop's precondition for compiled well-typed terms (`vm_safe_full_compiled`). |
| [Main.v](Main.v) | `vm_conv_sound` and its typed variants; `side_pre`. |
| [Reentry.v](Reentry.v) | The conversion's re-entries into the machine (`vm.ml`): closure application. |
| [ReentrySwitch.v](ReentrySwitch.v) | Re-entries into a stuck match: return type and branches. |
| [ReentryFix.v](ReentryFix.v) | Re-entries into a block of fixpoints (`Vm.reduce_fix`). |
| [ReentryBack.v](ReentryBack.v) | Re-entries backward: from a finite L2 run to L1. |
| [ConvM.v](ConvM.v) | `conv_val_m`: the conversion test with its re-entries backed by machine runs; `vm_conv_sound_m`. |
| [VrelMono.v](VrelMono.v) | The L1–L2 relation `vrel` is monotone in the function slots. |
| [Halting.v](Halting.v) | The slice and main theorems without the L1 termination hypothesis. |
| [HaltingTyped.v](HaltingTyped.v) | The same without the L1 progress hypothesis (from typing). |
| [ConvL3Read.v](ConvL3Read.v) | Reading the words of the L3 conversion test as L1 values (`rside`, `conv_ready`). |
| [ConvL3Whd.v](ConvL3Whd.v) | Head normal forms of words read as L1 values (`whd_val3`). |
| [ConvL3Code.v](ConvL3Code.v) | The code at a closure's entry, as the L3 test reads it. |
| [ConvL3Fix.v](ConvL3Fix.v) | Reading a block of fixpoints in the L3 test. |
| [ConvL3Reentry.v](ConvL3Reentry.v) | The re-entries of the L3 test, read as L1 runs. |
| [ConvL3Back.v](ConvL3Back.v) | The re-entries of the L3 test give L1 runs. |
| [ConvL3Sound.v](ConvL3Sound.v) | `conv3` refines `conv_val_m` (`conv3_refines`). |
| [ConvL3Typed.v](ConvL3Typed.v) | The same on typed values (`conv3_refines_typed`), without `conv_ready`. |
| [ReadyDefs.v](ReadyDefs.v) | Values ready for the L3 test, from typing (`vready`). |
| [ReadyClos.v](ReadyClos.v) | Re-entries into a typed closure make progress; typed values are ready. |
| [ReadySwitch.v](ReadySwitch.v) | Re-entries into a typed stuck match make progress. |
| [ReadyFix.v](ReadyFix.v) | Re-entries into a typed block of fixpoints make progress. |
| [MainL3.v](MainL3.v) | The main theorems with the conversion test on words (`vm_conv_sound_l3`, `vm_conv_sound_l3_typed`). |
| [MainL3Typed.v](MainL3Typed.v) | The main theorem without the readiness and termination hypotheses (`vm_conv_sound_l3_typed'`). |
