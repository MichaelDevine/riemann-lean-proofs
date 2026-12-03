# Direct distinct zeros

Michael Devine | mike@circumjovial.com | https://circumjovial.com

Assuming RH, this proof gives **85.75041244%** in each of (0,T] and (T,2T] in the lower limit, using five multiplicity classes. Both denominators count zeros with multiplicity. [Final theorem](src/FrontierDistinctFinal5.lean) · [Axiom audit](axioms.txt) · [Attribution](NOTICE.md) · [Paper](https://doi.org/10.5281/zenodo.24769703)

Use Python 3.11 or later, GNU time, Lean 4.35.0 at commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, compact runtime `compact-runtime-build-435-03` and Zeta23 release `compact-zeta-build-435-01`. Set `LEAN_PREFIX` to the toolchain directory and `LEAN_RUNTIME` to the extracted runtime. From this directory run:

```sh
./verify.sh /path/to/replay
```

The script checks the source manifests, compiles the dependency graph and runs the final axiom audit. Use a separate replay directory for each proof. Wide matrix checks can require substantial memory. The largest observed pilot peaked at 84.62 GiB. The shared Lean sources and candidate specification live in [SimpleDirect](../SimpleDirect/). Preparation resolves them relative to this directory.
