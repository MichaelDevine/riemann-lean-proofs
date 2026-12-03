# Notices for the Lean sources

Michael Devine · mike@circumjovial.com · https://circumjovial.com

The Lean sources in `src/` are distributed under the Apache License, Version 2.0 (`LICENSE-Apache-2.0.txt`).

## Modules written for this proof

The modules whose names do not begin with `Public` and are not `LocalisedPublic` were written for this proof by Michael Devine with the AI assistance named in the paper. Each carries his name, email address and website in its header.

Several of these modules adapt declarations or techniques from Kristian Muri Knausgård's public source described below, and their headers say so. Among them are the proof-transport modules (`MarkedTraceTransport`, `MarkedMixedTraceTransport`, `GramMellinTransport`, `GramGammaReduction`, `GramPrimeReduction`), the marked mixed-moment modules (`MixedFiniteTuples`, `MixedMarkedLimit`, `MixedSliceVariation` and the other `Mixed*` modules that name him), `GramCrossContinuity`, `GramCrossDiagonal`, `GramOuterDivisors`, `MarkedBoundedPhysical`, `SharedSimpleWindows` and `ClippedPhysicalGram`. Two modules reproduce his text more directly: `GramPublicDirichlet` replays the section `Src_Distinct67_WPF_MomDirichlet` of that source in a private namespace, and `GramBetaPhysical` contains its proof `Distinct67.WPF.MAA.beta_int`.

`CandidateSpec.lean` is rendered from the candidate-specification template of the public verifier at https://github.com/josusanmartin/riemann.

## Modules from Kristian Muri Knausgård's public development

`PublicFoundations.lean`, `PublicLayer000.lean` to `PublicLayer046.lean` and `LocalisedPublic.lean` contain 377 of the 419 source sections of the Lean file

> K. M. Knausgård, *A formal proof, assuming the Riemann hypothesis, that at least 85.669% of the zeros of the Riemann zeta function are distinct*, 28 November 2026, Apache-2.0. The copy used is the proof file of the public entry `knausgard-rh-localised-simple-71338` in the archive https://github.com/josusanmartin/riemann (commit `ce5748dddda13a3729cdbc60cda73f8e33915c0f`, `submissions/knausgard-rh-localised-simple-71338/proof/Solution.lean`, SHA-256 `698ea67279b5acf44fabe2c6087cee6bc4b467ed710f78050345db07ac3cc1f7`).

Changes made here (Apache-2.0 §4(b)):

- The sections were decoded from the packed form of that file and split into 49 modules for separate compilation. Each module begins with its imports and the two option lines `set_option maxHeartbeats 0` and `set_option maxRecDepth 100000`.
- A header comment naming the origin, this notice and the redistribution contact was added to each of the 49 modules.
- One line was changed, in the module `PublicLayer041`. In section `Src_Distinct67_WPC_Transport` the module test of the transport command also accepts module names that begin with `PublicLayer`, the names of the split modules.
- The 42 sections that the 49 modules do not need were left out, together with that file's packed-source decoder and its three candidate theorems. The omitted sections are `Src_Distinct67_WPF_*` (that entry's certificate data, checker and soundness proofs), `Src_Distinct67_WPE_*`, `Src_Distinct67_Algebra`, `Src_Distinct67_Unweight`, `Src_Distinct67_Limit` and `Src_Distinct67_Programme`.

No other text of these sections was changed. The original notice of the file follows in full.

```
A formal proof, assuming the Riemann hypothesis, that at least 85.669% of the zeros of the Riemann zeta function
are distinct. Kristian Muri Knausgård, 28 November 2026.

Precisely, N_d >= (85669/100000 - o(1)) N on (T, 2T] and on (0, T]; under RH every zero is on the line, so
N0star = N_d.

Method: the localised matrix-inequality certificate of the author's paper "Distinct zeros of the Riemann zeta
function beyond 6/7", in a small configuration.  At a zero rho of multiplicity m, the explicit formula with a test
function that depends on the zero gives, for every window g on [-1/2, 1/2] and short prime polynomials x, positive
semidefinite matrices (-Q - Q* - mu c c*) (x) x x* on the zeros with m >= mu, where Q collects the windows' explicit
formulas.  The letters are Y, X (one prime) and S = J_2[1] (two primes) of Xu, the hat atoms of the grid 1/8 on
(0, 1], their products of length <= 1, and Xu's witness q: 36 coordinates.  Averaged over the zeros, the pairings of
these words (the long mixed moments of Xu's Theorem 5.1, proved here for these words) and the detector moments of
the mollified derivative zeta'(rho) B(rho) (Bui and Heath-Brown's mollifier, tapers x, ..., x^4) turn the
inequalities for three classes of zeros (m = 1, m = 2, m >= 3) into a semidefinite programme.  A rational
certificate (eleven multipliers Z = F F^T, F lower triangular on the grid 2^-32) is checked in the kernel by
`decide` and gives N_d/N >= 0.8566967116 > 85669/100000, and so, by N_s >= 2 N_d - N, N_s/N > 71338/100000.

Packed source.  The development is carried in compressed form in the string literals of the commands
`#unpack_source`, whose decoder is the plain-text section `PackedSource` that follows this comment.  Each command
decodes its text and elaborates it command by command in this file's environment, so every declaration is
elaborated, kernel-checked and exported as usual; the three candidate theorems at the end of the file are plain
text.  The blocks hold, with comments and the declarations that the candidate theorems do not use removed, the
Lean proof of the paper (sections Src_Distinct67_*, with the certificate data of this configuration) and the modules
of knausgard-rh-two-prime-855366 that it uses (sections Src_BHB_*, Src_D9_*, ...: the formal proof of Bui and
Heath-Brown's theorem and the reflected moments).  The kernel check of the certificate and its data come first, as
they need no other section.

Paper: K. M. Knausgård, "Distinct zeros of the Riemann zeta function beyond 6/7",
https://www.alphaxiv.org/abs/2611.riemann-zeta-distinct-zeros; its Lean proof gives 0.8573 for distinct zeros and
0.7146 for simple zeros with a larger certificate.

Credits.  The letters, the relaxation by matrix inequalities and the long mixed moments (Theorem 5.1) are due to
Yuanda Xu, arXiv:2611.34546.  The mollified moments and the proportion 19/27 of simple zeros are due to
H. M. Bui and D. R. Heath-Brown, Bull. London Math. Soc. 45 (2013), after J. B. Conrey, A. Ghosh and S. M. Gonek;
their formal proof is the author's earlier Lean work (K. M. Knausgård, "Distinct zeros of the Riemann zeta function
and the third moment of multiplicities", and "Simple zeros of the Riemann zeta function beyond 19/27").  The
explicit formula and the zero-counting infrastructure are those of Anthropic's library Zeta23 (Apache-2.0).
Drafted with Claude (Anthropic); the modules of the earlier entries also with GPT-6.2 Astra.
SPDX-License-Identifier: Apache-2.0
```

## Libraries

The sources import Mathlib and the Zeta23 library (Anthropic PBC, Apache-2.0, https://github.com/anthropics/formal-math). They were built against the versions pinned by the public verifier at https://github.com/josusanmartin/riemann (runtime release `compact-runtime-build-435-03`, Zeta23 release `compact-zeta-build-435-01`, Lean 4.35.0).
