# Riemann Lean proofs

Lean proofs about zeros of the Riemann zeta function, shared by Michael Devine.

## Xu's Theorem 1 and our follow-on work

Yuanda Xu proved under the Riemann hypothesis that the asymptotic lower proportion of simple zeros is at least **71.27406684%**. The denominator counts all nontrivial zeros of positive ordinate up to height T with multiplicity. Xu's proof combines a local multiplicity inequality, mixed moments and an exact fourth-moment certificate. A Lean formalization following his argument is in progress. [Xu's paper, Sections 3, 5, 6 and Appendix A](https://arxiv.org/html/2611.34546v1) · [Challenge statement](https://www.riemannzeta.fun/challenges/simple-zeros/xu)

### Formalization of Xu's published proof (partial)

[XuDualResidual.lean](Proofs/XuOriginal/XuDualResidual.lean) proves two steps from Sections 6.4 and 6.6. The first bounds the total error from the residual coefficients of the dual certificate. The second derives the stated threshold from rational bounds on the certificate constant and its error. Lean 4.35.0 checked both lemmas. To complete Theorem 1 by this route, the analytic estimates must supply the constraints and Xu's rational matrices must satisfy them. Appendix A describes the matrices as ancillary data. [Xu's proof and certificate description](https://arxiv.org/html/2611.34546v1#S6.SS6)

### Alternative derivation of the numerical threshold

[XuSimpleZeros.lean](Proofs/XuSimpleZeros.lean) proves the published numerical threshold by Michael Devine's distinct-zero argument. If D counts distinct zero locations, S counts simple zeros and N counts zeros with multiplicity, then S ≥ 2D − N. Our eight-detector estimate for D gives the result. The declaration in this file states Xu's threshold. For the method references in the source header, the corresponding statements in Xu's v1 are Lemmas 2.1, 2.3, 2.5, 3.1 and 4.3, and Propositions 6.1 and 6.3. [Xu's paper](https://arxiv.org/html/2611.34546v1)

**Verification.** Lean 4.35.0 accepted the declaration `xu_simple_zeros` against the compiled distinct-zero proof with axioms `propext`, `Classical.choice` and `Quot.sound`. The standalone replay of this exact file was launched separately.

This formalization was developed with Astra 6.2, Claude Opus 5.5, Claude Fable 5.2, and Gemini Neon and Carbon.

## Reproduce the check

Use x86-64 Linux with Bash, Git, curl, Python 3, tar and zstd. The following commands install the board's public, checksum-pinned Lean 4.35.0 toolchain and compiled dependencies in a fresh directory. Run them from the repository root. An existing installation made at the same pins can be reused by running the final command alone.

```sh
bundle=$(mktemp -d)
pin=3e027803de62d0ecc90b8eaa639fb861836cff6a
git init -q "$bundle/board"
git -C "$bundle/board" sparse-checkout set boat/compact challenge
git -C "$bundle/board" fetch -q --depth=1 --filter=blob:none https://github.com/josusanmartin/riemann.git "$pin"
git -C "$bundle/board" checkout -q --detach FETCH_HEAD
bash "$bundle/board/boat/compact/install-toolchain.sh" "$bundle/lean"
bash "$bundle/board/boat/compact/install-runtime.sh" "$bundle/runtime" "$bundle/board/challenge/compact-runtime.json"
bash verify.sh "$bundle"
```

The file prints the axioms of `xu_simple_zeros`. The RH premise is an explicit argument to that theorem. [Pinned verifier source](https://github.com/josusanmartin/riemann/tree/3e027803de62d0ecc90b8eaa639fb861836cff6a/boat/compact) · [Zeta23 source](https://github.com/anthropics/formal-math/tree/3635e74826a4c1fcece7d1cd2b6fa75e43a00510)
