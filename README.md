# Riemann Lean proofs

Lean proofs about zeros of the Riemann zeta function, shared by Michael Devine.

## Published lower bounds

Michael Devine | mike@circumjovial.com | https://circumjovial.com

Under RH the following lower limiting proportions hold in both height windows (0, T] and (T, 2T]. Each denominator counts nontrivial zeros with multiplicity.

| Proof | Bound | Verification |
| --- | ---: | --- |
| [Direct simple zeros](Proofs/SimpleDirect/) | 71.50076642864270% | Lean theorem and axiom audit |
| [Direct distinct zeros](Proofs/DistinctDirect/) | 85.75041244% | Lean theorem and axiom audit |
| [Simple zeros from distinct zeros](Proofs/SimpleFromDistinct/) | 71.50082488% | Lean corollary and axiom audit |
| [Multiplicity at most three](Proofs/MultiplicityAtMostThree/) | 99.7389025333% | Written proof with separately checkable Lean components |

Each directory has its own `verify.sh`. The distinct proof uses 842 modules from the direct simple proof by relative path. [December paper](https://doi.org/10.5281/zenodo.24769703) · [Multiplicity paper and analytic supplement](https://doi.org/10.5281/zenodo.24639202)

## Adding a proof

Give each newly achieved bound or other result a separate directory under `Proofs/`. For a lower bound, use the quantity and its published proportion, for example `SimpleZeros0.7150076642864270/`. Preserve enough digits to distinguish successive results. For a theorem with no numerical bound, use a descriptive theorem name. Keep each earlier result at its published path.

Each directory contains the statement, hypotheses, attribution, replay instructions and its own `verify.sh`. Keep shared Lean modules in the directory of the proof that introduced them and resolve them by relative path. The README identifies any previously compiled proof needed for a short corollary and distinguishes a complete Lean theorem from a written argument with formalized components.

## Xu's Theorem 1 and our follow-on work

Yuanda Xu proved under the Riemann hypothesis that the asymptotic lower proportion of simple zeros is at least **71.27406684%**. The denominator counts all nontrivial zeros of positive ordinate up to height T with multiplicity. Xu's proof combines a local multiplicity inequality, mixed moments and an exact fourth-moment certificate. Two lemmas from his argument are available below. [Xu's paper, Sections 3, 5, 6 and Appendix A](https://arxiv.org/html/2611.34546v1) · [Challenge statement](https://www.riemannzeta.fun/challenges/simple-zeros/xu)

### Fixed challenge submission and stronger corollary

[XuSimpleZeros.lean](Proofs/XuTheorem1/XuSimpleZeros.lean) proves the published numerical threshold by Michael Devine's distinct-zero argument. If D counts distinct zero locations, S counts simple zeros and N counts zeros with multiplicity, then S ≥ 2D − N. Our eight-detector estimate for D gives the result. The declaration in this file states Xu's threshold. The source header cites the numbering in Xu's v1. In comments inside the packed modules, the witness moments labelled Lemma 4.2 refer to Lemma 4.3, the letter pairing labelled Proposition 6.2 refers to Proposition 6.1, and the semidefinite relaxation labelled Proposition 6.4 refers to Proposition 6.3. [Xu's paper](https://arxiv.org/html/2611.34546v1)

[DevineSimpleZeros.lean](Proofs/DevineSimpleZeros2026/DevineSimpleZeros.lean) states the stronger cumulative simple-zero conclusion explicitly under RH. Its exact proportion is twice our distinct-zero constant minus one, which gives **71.27988084695677%** rounded down. The gain over Xu's stated bound is approximately **0.00581401 percentage points**. Both results use the same denominator and height interval.

**Verification.** Lean 4.35.0 accepted the declaration `xu_simple_zeros` against the compiled distinct-zero proof with axioms `propext`, `Classical.choice` and `Quot.sound`. Lean also checked the stronger corollary against the compiled eight-detector proof with the same three axioms.

This formalization was developed with Astra 6.2, Claude Opus 5.5, Claude Fable 5.2, and Gemini Neon and Carbon.

### Formalization of Xu's published proof (partial)

[XuDualResidual.lean](Proofs/XuOriginal/XuDualResidual.lean) proves two steps from Sections 6.4 and 6.6. The first bounds the total error from the residual coefficients of the dual certificate. The second derives the stated threshold from rational bounds on the certificate constant and its error. Lean 4.35.0 checked both lemmas. To complete Theorem 1 by this route, the analytic estimates must supply the constraints and Xu's rational matrices must satisfy them. Appendix A describes the matrices as ancillary data. [Xu's proof and certificate description](https://arxiv.org/html/2611.34546v1#S6.SS6)

## Reproduce the check

Use x86-64 Linux with Bash, Git, curl, Python 3, tar and zstd. The following commands install the board's public, checksum-pinned Lean 4.35.0 toolchain and compiled dependencies in a fresh directory. Run them from the repository root. An existing installation made at the same pins can be reused by running the per-proof scripts.

```sh
bundle=$(mktemp -d)
pin=3e027803de62d0ecc90b8eaa639fb861836cff6a
git init -q "$bundle/board"
git -C "$bundle/board" sparse-checkout set boat/compact challenge
git -C "$bundle/board" fetch -q --depth=1 --filter=blob:none https://github.com/josusanmartin/riemann.git "$pin"
git -C "$bundle/board" checkout -q --detach FETCH_HEAD
bash "$bundle/board/boat/compact/install-toolchain.sh" "$bundle/lean"
bash "$bundle/board/boat/compact/install-runtime.sh" "$bundle/runtime" "$bundle/board/challenge/compact-runtime.json"
export LEAN_PREFIX="$bundle/lean" LEAN_RUNTIME="$bundle/runtime"
bash Proofs/XuOriginal/verify.sh
bash Proofs/XuTheorem1/verify.sh
bash Proofs/DevineSimpleZeros2026/verify.sh
```

The command prints the axioms of `xu_simple_zeros` and `devine_simple_zeros_fullscale`. The RH premise is an explicit argument to that theorem. [Pinned verifier source](https://github.com/josusanmartin/riemann/tree/3e027803de62d0ecc90b8eaa639fb861836cff6a/boat/compact) · [Zeta23 source](https://github.com/anthropics/formal-math/tree/3635e74826a4c1fcece7d1cd2b6fa75e43a00510)
