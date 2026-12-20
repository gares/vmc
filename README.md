# VMC: a verified VM for Rocq

Rocq can check that two terms are convertible with a bytecode virtual
machine, the one behind `vm_compute`. It is fast, but it is a large piece of
OCaml and C code that the kernel has to trust.

VMC is a proof, written in Rocq, that this trust is justified: when the
virtual machine says that two well-typed terms are convertible, they are
convertible in PCUIC, [MetaRocq](https://github.com/MetaRocq/metarocq)'s
formal description of Rocq's type theory (extended with eta). The proof goes
down to the C code of the interpreter, verified with
[RefinedC](https://plv.mpi-sws.org/refinedc/).

**Website:** <https://gares.github.io/vmc/>

## Status

- 84 of the 141 instructions of the machine are verified: everything except
  primitive integers, floats, arrays and strings, and universe instances.
- The verified interpreter runs inside Rocq 9.3.1. It compiles the Four Color
  Theorem using verified instructions only, 4% slower than the original.
- The bytecode compiler and the conversion test, written in OCaml, are ported
  to Rocq by hand. The theorem is about the ports, which are tested against
  the originals.

[README.theorems.md](README.theorems.md) says exactly what is proved and what
is trusted.

## Where to look

| Path | Contents |
|---|---|
| [theories/Main/Top.v](theories/Main/Top.v) | The main theorem, with each hypothesis explained |
| [README.theorems.md](README.theorems.md) | Reading guide: the theorems, the layers of the proof, the trusted base |
| [theories/](theories) | The Rocq models and proofs, one directory per layer |
| [c/src/](c/src) | The verified C interpreter, with its RefinedC specifications |
| [c/DISCREPANCIES.md](c/DISCREPANCIES.md) | Every difference from Rocq's original C code |
| [c/PERF.md](c/PERF.md) | Benchmarks |

## Building

You need `opam` 2.1 or later, a C compiler, about 10 GB of disk, and an hour
or more. The full list of prerequisites is in
[README.setup.md](README.setup.md).

```bash
scripts/setup.sh                      # sources and a local opam switch
eval $(opam env --switch=. --set-switch)
scripts/check.sh                      # build and check everything
```

## Authors

[Enrico Tassi](https://www-sop.inria.fr/members/Enrico.Tassi/) and
[Benjamin Grégoire](https://www-sop.inria.fr/members/Benjamin.Gregoire/).
The proofs were developed with Claude Code under their direction.

## License

VMC is distributed under the GNU Lesser General Public License, version 2.1
or (at your option) any later version ([LICENSE](LICENSE)).

The C code in [c/src/](c/src) is derived from the virtual machine of
[Rocq](https://github.com/rocq-prover/rocq) (`kernel/byterun`), copyright
INRIA, CNRS and contributors. It keeps Rocq's license: version 2.1 of the same
license, without the option of a later version.

[theories/Test/Cf001.v](theories/Test/Cf001.v) holds definitions copied from
[MathComp](https://github.com/math-comp/math-comp) and from the
[Four Color Theorem](https://github.com/coq-community/fourcolor), copyright
Microsoft Corporation and Inria. It keeps their license, CeCILL-B
([theories/Test/LICENSE.CeCILL-B](theories/Test/LICENSE.CeCILL-B)).
