# theories/Test: checkers for testing

This directory contains versions of the models that can be executed. The
differential tests in `scripts/` use them. They are not used by the main
theorems.

| File | Contents |
|---|---|
| [ConvL3Check.v](ConvL3Check.v) | A checker that can be executed and that follows the rules of `conv3` ([../Refine/ConvL3.v](../Refine/ConvL3.v)) one by one, for a conversion problem `pb`. The script `scripts/conv3diff.sh` uses it. |
