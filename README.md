# Riemann Lean proofs

Lean proofs about zeros of the Riemann zeta function, shared by Michael Devine.

| File | Theorem | Hypothesis |
| --- | --- | --- |
| [XuSimpleZeros.lean](Proofs/XuSimpleZeros.lean) | Yuanda Xu's Theorem 1. For every positive ε and every sufficiently large T, the proportion of simple zeros up to height T is at least 0.7127406684 − ε. | Riemann hypothesis |

The denominator counts all nontrivial zeros with positive ordinate up to T, with multiplicity. The numerator counts simple zeros in the same interval. The paper and the challenge specify the target independently. [Yuanda Xu, Theorem 1](https://arxiv.org/abs/2611.34546) · [Challenge statement](https://www.riemannzeta.fun/challenges/simple-zeros/xu)

**Draft verification status.** Lean 4.35.0 accepted the exact declaration `xu_simple_zeros` against our compiled distinct-zero proof. It reported `propext`, `Classical.choice` and `Quot.sound`. Verification of the standalone file in this revision is in progress.

Our proof derives Xu's statement from our eight-detector distinct-zero estimate under RH. If S zeros are simple, D zero locations are distinct, and N counts multiplicity, then N ≥ S + 2(D − S). Applying this inequality up to height T yields Xu's stated bound. The Lean file credits the upstream mathematics and formalizations. The proof was developed with Astra 6.2, Claude Opus 5.5, Claude Fable 5.2, and Gemini Neon and Carbon.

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
