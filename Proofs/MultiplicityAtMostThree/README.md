# Zeros of multiplicity at most three

Michael Devine | mike@circumjovial.com | https://circumjovial.com

Under RH at least **99.7389025333%** of zero indices in each of (0,T] and (T,2T] belong to locations of multiplicity at most three in the lower limit. The [paper](Paper.pdf) and [analytic supplement](AnalyticSupplement.pdf) give the written proof. [Zenodo publication](https://doi.org/10.5281/zenodo.24639202)

Lean checks the matrix certificate, finite counting, derivative vanishing and transfer from the uniform shift estimate. The uniform shift estimate and higher-derivative moment asymptotics are supplied in writing. [Exact scope of the formalization](multiplicity-replay.md)

Set `LEAN_PREFIX` and `LEAN_RUNTIME` to the Lean 4.35.0 toolchain and compact runtime specified below, then run `./verify.sh` from this directory. It checks the rational arithmetic, compiles the Lean components and prints the axiom audit. The pinned Lean commit is `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Use the board's `compact-runtime-build-435-03` with `compact-zeta-build-435-01`.

The later [December paper, Section 4](https://doi.org/10.5281/zenodo.24769703) gives **99.75638232%** subject to additional analytic estimates.
