# Proving `rocq/kernel/parray.ml`: trial report

Outcome: CFML works. The six operations the VM calls (`make`, `get`,
`default`, `set`, `copy`, `length`) and `reroot`/`rerootk` of an adapted
copy of `parray.ml` are proved in CFML (total correctness, Separation
Logic), with the specifications restated against `theories/Spec/ArrOps.v`.
No `admit`; every proof step takes under 0.2 s, the whole development
checks in about 5 s.

## 1. What has to be proved

Code (`parray.ml`, 64-bit): `type 'a t = 'a kind ref` and
`kind = Array of 'a UArray.t * 'a | Updated of int * 'a * 'a t`.

Representation invariant, per *family* (the handles sharing one underlying
array, created by one `make` or `copy`, extended by `set`):

- a set `S` of handles (OCaml `ref` cells), a ghost map `D : handle → list`
  giving the logical value of each handle, and one default `d`;
- exactly one root `r ∈ S`: `!r = Array (a, d)` with `a` an array whose
  contents is `D r`;
- every other `p ∈ S` holds `Updated (i, v, q)` with `q ∈ S`,
  `0 ≤ i < |D r|` and `D p = (D q)[i := v]`; all `D p` have the same length;
- the successor graph is acyclic (every handle is accessible for "is the
  successor of"), which is also the termination argument of `rerootk`.

Specifications, with `(D p, d)` the `ArrOps` value `(l, d)` of the handle
`p` and `to_Z i` the integer the VM passes:

- `get p i` returns `arr_get (D p) d i`; `default p` returns `d`;
  `length p` returns `arr_length (D p)`;
- `set p i e` returns a handle `t` of the same family, with
  `D' t = arr_set (D p) i e` (a fresh handle in range, `p` itself out of
  range);
- `make n d` returns the root of a new family `{p}` with
  `D p = arr_make n d`; `copy p` returns the root of a new family `{q}` with
  `D q = D p`.

Persistence: no operation changes the value of an existing handle. Within
the family, `D'` agrees with `D` on `S` (`rerootk` rewrites the cells of a
whole path and the shared array, but not the values); other families are
untouched (frame rule).

Points delicate for a tool:

- `UArray` is an `Obj.t array` with `Obj.magic`'d `unsafe_get`/`unsafe_set`,
  so that it is never a flat float array (`make` fills an array created with
  `Obj.repr ()`). No OCaml verifier models `Obj`; the trial replaces it by
  `'a array` (A1).
- `Uint63` arguments: on 64 bits `Uint63.t = int`, `le`/`lt` are unsigned
  comparisons (a `lxor 0x4000000000000000` trick), `of_int` and
  `to_int2 i = (0, i)` are the identity. CFML's `int` is the mathematical
  `Z`; the trial represents a `Uint63.t` by its unsigned value in
  `[0, 2^63)` (A2).
- `assert false` in `get`, `default`, `copy`: unreachable because `p` is the
  root after `reroot p`; this must be part of `reroot`'s postcondition (it
  is: the returned invariant has root `p`).
- `rerootk` is in continuation-passing style: each step allocates a closure
  `k'` that, once the successor is the root, swaps one array cell and flips
  one edge. Its specification quantifies over the continuation and its
  postcondition, and is proved by induction on accessibility.
- Termination needs the acyclicity invariant; preservation of acyclicity
  under the edge flip is `ParrayAcc.acc_flip`, shared by `rerootk` and
  `set`.

## 2. Tools tried

### (a) CFML: works

- Source: https://github.com/charguer/cfml, commit `4359c19` (2025-03-18,
  "fix readme"). The opam packages `coq-cfml*` stop at 20220112 and are not
  usable on Rocq 9 (not tried). The README says "tested with Coq v8.20" and
  "OCaml version < 5".
- Separate switch `/Users/bgregoir/gitolite/vmc-ocaml-proofs/cfml-switch`
  (`ocaml-base-compiler.4.14.2`, menhir 20260209, pprint 20230830,
  rocq-core 9.1.0, rocq-stdlib 9.0.0, coq-tlc 20260120). The project's
  switch was not modified.
- Problems met and workarounds:
  - `opam install dune` failed twice in the new switch:
    `The compilation of dune.3.23.1 failed at "ocaml boot/bootstrap.ml -j 15"`
    (exit 255), then the same for 3.25.0; running the bootstrap by hand shows
    the child `ocamlc.opt -config` reported as killed by a signal. The
    project's `dune` 3.23.1 executable was copied into the switch and
    registered with `opam install --fake dune.3.23.1`. The first attempt at
    `rocq-runtime.9.1.0` then failed with `Error while running '.../ocamlfind
    ocamlc -version' (killed by signal -7)`; the same install, retried a few
    minutes later, succeeded, and a later `rocq compile` of the proofs was
    once killed too (exit 137) and passed when rerun. These SIGKILLs are
    intermittent and come from the machine, not from the tools (cause not
    found; other agents' builds were running).
  - CFML's `make depend` fails on its examples (`Error: Unbound module
    MList` for `examples/PairingHeap`); the library (`lib/coq`,
    `lib/stdlib`) was built alone with `rocq makefile` and compiles on
    Rocq 9.1 + TLC 20260120 without change (deprecation warnings only).
  - `cfmlc` rejected the pattern `Updated _` for a 3-argument constructor
    (`Error: The constructor Updated expects 3 argument(s), but is applied
    here to 1 argument(s)`): written `Updated (_, _, _)` (A3).
  - CFML's `lib/stdlib/Array_proof.v` has an unclosed comment
    (`(* TODO: complete`) that comments out the specifications of
    `Array.init`, `copy`, `fill`, `iter`, `sub`: the specification of
    `Array.copy` is assumed (`array_copy_spec`).
  - Proof engineering only: the type parameter of the generated
    characteristic formulae must be given by hand
    (`eapply (@rerootk_cf__ B _ A _)`), and the cells must be described with
    `Ref` (`r ~~> v` of CFML's Pervasives), not `Hsingle`.
- The generator accepts `Parray.ml` with the adaptations below.

Adaptations of `Parray.ml` (each weakens the claim; the code of each
function is otherwise unchanged):

- A1. `UArray` is replaced by OCaml's `Array` (bounds-checked `get`/`set`,
  whose bounds are proved, so they behave as `unsafe_get`/`unsafe_set`);
  `UArray.make n x` (an `Obj.repr ()` array filled with `x`) is replaced by
  `Array.make n x`. The representation side (never a flat float array) is
  not modelled.
- A2. `Uint63.t` values are OCaml `int`s read as their unsigned value:
  `Uint63.le zero n` is `0 <= n`, `Uint63.lt x y` is `x < y`, `Uint63.of_int`
  and `length_to_int` are the identity. That this is what `uint63_63.ml`
  computes on `[0, 2^63)` is not proved.
- A3. `Updated _` is written `Updated (_, _, _)`.
- A4. Only `trunc_size`, `rerootk`, `reroot`, `length_int`, `length`, `get`,
  `set`, `default`, `make_int`, `make`, `copy` are kept; `of_array`,
  `unsafe_of_obj`, `init`, `to_array`, `map`, `fold_left`, `fold_left2`
  (and the cache) are not called by the VM.

### (b) Zoo, Osiris: not tried

Zoo (https://github.com/clef-men/zoo, commit `e7282bf`, cloned for
inspection only): its opam files require `ocaml >= 5.5` with a custom OCaml
compiler (branch `generative_constructors` of `clef-men/ocaml`) for the
`ocaml2zoo` translator, `rocq-core = 9.2.0`, `rocq-iris =
dev.2026-07-19.0.5b67fadf` and `rocq-diaframe`. Unverified beyond reading
these files; it would be a second, heavier switch. Osiris: not looked at.

### (c) Why3 / Cameleer / GOSPEL: not tried

`why3` 1.2–1.9 and `gospel` 0.1–0.3.1 are in opam, `cameleer` is not.
Unverified. A Why3 proof would give a result outside Rocq that VMC could
only cite, not import.

### (d) Hand transcription: not needed

## 3. What is proved

In `cfml/Parray_proof.v`, with `Fam S D d` the family predicate above
(`\exists M r a c, \[Inv M r a c d D /\ dom M = S] \* Group Ref M \* a ~> Array c`):

- `rerootk_spec`: for any continuation `k` and postcondition `Q`, if `k a`
  satisfies `Q` from every state whose root is `t` (same handles, same `D`),
  then `rerootk t k` satisfies `Q`;
- `reroot_spec`: `reroot t` returns `a` and leaves a state of root `t`,
  same handles, same `D`, array contents `D t`;
- `get_spec`, `default_spec`, `length_spec`: the result is
  `lget (D p) d n`, `d`, `length (D p)`, and the postcondition is
  `Fam S D d` again;
- `set_spec`: `set p n e` returns `t` with `Fam S' D' d`, `S ⊆ S'`,
  `t ∈ S'`, `∀ q ∈ S, D' q = D q`, `D' t = lset (D p) n e`;
- `copy_spec`: `Fam S D d \* Fam {q} (fun _ => D p) d` for the result `q`;
- `make_spec`: `Fam {p} (fun _ => lmake n d) d` for the result `p`.

In `cfml/ParrayArrOps.v`, with `n = Uint63.to_Z i`: `lget l d n = arr_get l d i`,
`lset l n e = arr_set l i e`, `lmake n d = arr_make n d`, and
`length l = to_Z (arr_length l)` when `|l| <= max_length`; hence
`get_arrops`, `set_arrops`, `make_arrops`, `length_arrops`, the
specifications of §1 in `ArrOps` terms (`ArrOps.v` is the project's file,
compiled in the CFML switch with `rw` renamed `rewrite`).

## 4. What is assumed

`Print Assumptions` of the specifications (`cfml/Assumptions.v`) lists:

- the characteristic formulae `*_cf__` of `Parray.ml` and of CFML's
  Pervasives (`ref`, `!`, `:=`), generated by `cfmlc` as axioms: CFML's
  generator, and its reading of OCaml, are trusted;
- CFML's axiomatised array primitives (`Array_proof.get_spec`, `set_spec`,
  `length_spec`, `make_spec`) and `array_copy_spec` (ours, see §2);
- `WPHeader.Use_Enc_any.Enc_any` (any Rocq type is a type of OCaml values);
- TLC's classical axioms (`fun_ext_dep`, `prop_ext`,
  `indefinite_description`, `inj_pair2`, `proof_irrelevance`);
- for the `ArrOps` restatements, Rocq's `PrimInt63` primitives and
  `Uint63Axioms`.

Beyond `Print Assumptions`: the adaptations A1–A4; OCaml's compiler and
runtime (CFML's semantics has no GC, no `Obj`, unbounded `int`); the
64-bit `Uint63` implementation; and that the VM's calls pass OCaml values
of the expected types (`Vmsymtable.eval_caml_prim`).

## 5. Connection to VMC

The VM proof trusts, in `c/src/vm_state.h` (`rocq_caml_call{1,2,3}_vm`) and
`theories/Repr/ModelParray.v` (`arr_words_ok`, `arr_call_result`, an
array handle as the pseudo-block `Block parray_tag (d :: l)`), that the
OCaml closure of each operation returns `ArrOps.arr_eval`'s result, returns
a fresh handle for `make`, `copy` and `set` in range, and "changes no
existing block".

The CFML result justifies the logical part of that trusted statement: the
value returned for each operation (`*_arrops`), the freshness of the
handles (`make`, `copy`, in-range `set`), and the reading of "changes no
existing block" as *denotations*: `reroot` does rewrite existing cells and
the shared array, but every existing handle keeps its value (`D'` agrees
with `D`, other families are framed). It does not justify the memory side:
how a handle, an `int` or an element is laid out in VM blocks and words,
how the OCaml GC moves them, `Obj.magic`, and the float-array trick (A1).

What remains trusted after it: OCaml's compiler and runtime, CFML's
generator and its axioms (§4), the adaptations A1–A4, and the
correspondence between OCaml values and VM blocks (`arr_words_ok`,
`parray_at`).

Replaying the proof at the level of VMC's heap model (blocks and words) to
remove the abstract handle: possible, but it is a different and larger
piece of work than this trial.

- The abstract `parray_at a l d` is per handle and separable; the real
  representation shares one array and a version graph among all the
  handles of a family, so `parray_at` would become a family-level resource
  (an iterated conjunction over the family plus ghost state mapping handles
  to values), and the handlers' and `vm_mem`'s interfaces change.
- The code would be transcribed by hand as heap transformers over
  `gmap blk block` (a `ref` as a tag-0 block of size 1, `Array (a, d)` and
  `Updated (i, v, p)` as tag-0/tag-1 blocks, the array as a tag-0 block,
  `rerootk`'s closures as closure blocks): the transcription is then
  trusted instead of CFML's generator.
- The invariant must be stable under collections (relocation by
  `vmlay_set_addr`), since `ref`, `Updated`, `Array.make`/`copy` and the
  closures of `rerootk` allocate.

Estimate from what was proved here: the invariant and its lemmas
(`ParrayAcc.v`, `Inv`, `inv_step`, about 150 lines) and the list lemmas of
`ParrayArrOps.v` carry over almost as they are; the CFML proofs of the
eight functions are about 270 lines thanks to `xapp`/`xsimpl`, and
without that automation, in VMC's model, the same proofs plus the
transcription would be roughly 3 to 4 times larger (800–1200 lines), plus
200–400 lines for stability under GC and the change of `parray_at`, plus
the rework of the handlers that use `parray_at`: about 1500–2500 lines in
total.

## 6. Recommendation

Keep the CFML development as the justification of the logical behaviour of
the six callbacks, and cite it in the trusted base (README.theorems.md)
next to the trusted specification, with the adaptations A1–A4 and the CFML
axioms. It removes the most error-prone part of the trust (rerooting,
persistence, the out-of-range cases, `trunc_size`) at the price of a
separate switch. Replaying it in VMC's heap model is worth doing only if
the abstract handle has to disappear from the memory model; it is then a
project of its own (§5), which can reuse the invariant and the acyclicity
argument proved here.
