# Proof of the OCaml persistent arrays (`rocq/kernel/parray.ml`)

The VM implements the six operations on primitive arrays by calling the
OCaml functions of `parray.ml`. This directory proves an adapted copy of
that code correct with CFML, a separate tool on a separate Rocq: it is not
part of the project's build and nothing in `theories/` depends on it.
[REPORT.md](REPORT.md) gives what is proved, what is assumed, and how it
relates to the trusted specification the VM proof uses.

## Tool

- CFML (Charguéraud), commit `4359c19` of https://github.com/charguer/cfml:
  the generator `cfmlc` turns `Parray.ml` into characteristic formulae
  (`Parray_ml.v`), and the Rocq library of CFML (Separation Logic, total
  correctness) is used to prove specifications against them.
- TLC 20260120, Rocq 9.1.0, rocq-stdlib 9.0.0, OCaml 4.14.2, in an opam
  switch of its own, outside the repository.

## Building

1. `ROOT=<dir outside the repository> ./setup-cfml.sh` creates the switch
   `$ROOT/cfml-switch` and builds CFML in `$ROOT/src/cfml` (about 30 minutes;
   the project's switch is only read, for its `dune` executable).
2. `CFML_SRC=$ROOT/src/cfml SWITCH=$ROOT/cfml-switch cfml/build.sh` checks
   the proofs (a few seconds) and prints the assumptions of the main
   specifications.

The defaults of both scripts are the directories of the machine the proof
was made on (`/Users/bgregoir/gitolite/vmc-ocaml-proofs`).

| Path | Contents |
|------|----------|
| [cfml/](cfml/README.md) | The adapted OCaml code, the proofs and the build script. |
| `setup-cfml.sh` | Creates the switch and builds CFML. |
| `REPORT.md` | The trial: tools tried, what is proved and assumed, recommendation. |
