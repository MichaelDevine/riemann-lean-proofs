# Simple zeros from distinct zeros

Michael Devine | mike@circumjovial.com | https://circumjovial.com

Assuming RH, the paper deduces **71.50082488%** simple zeros in both (0,T] and (T,2T]. Write N for the number counted with multiplicity, D for distinct locations and S for simple locations. The finite inequality 2D ≤ N + S converts the [direct distinct result](../DistinctDirect/src/FrontierDistinctFinal5.lean) to a simple-zero floor of 2 × 0.8575041244 − 1.

[Lean corollary](SimpleFromDistinct.lean) · [Axiom audit](axioms.txt) · [Published argument](https://doi.org/10.5281/zenodo.24769703)

Set `LEAN_PREFIX` and `LEAN_RUNTIME` to the same pinned Lean 4.35.0 toolchain and compact runtime as the distinct proof. Run `./verify.sh /path/to/distinct-replay/build` using that proof's compiled objects. The script checks the counting corollary and prints its axioms.
