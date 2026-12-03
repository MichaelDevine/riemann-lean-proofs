# Checking the multiplicity-at-most-three proof components

Michael Devine | mike@circumjovial.com | https://circumjovial.com

The paper proves a lower limiting proportion of 99.7389025333% under RH in each window. Both counts weight a zero by its multiplicity. The following Lean 4.35.0 declarations check individual steps in the proof.

| Declaration | Conclusion and inputs |
| --- | --- |
| `ZenodoM20.global_pointwise`, `ZenodoM20.local_pointwise` | The full quadratic form is at least a for every real and imaginary coordinate vector with constant coordinate 1. When the twelve real derivative coordinates vanish, the lower bound improves to b plus a specified multiple of the local prime sum expression. Three integer Gram factorizations prove the matrix inequalities. |
| `ZenodoM20.reflected_interval`, `ZenodoM20.expectation_eq`, `ZenodoM20.rate_bound` | The polynomial bin integrals and the contraction of the stated moment tables give the rational value E. The exact ratio (b − E)/(b − a) exceeds the printed floor. The forward terms cancel under the supported bin-pair vanishing hypothesis in `ZenodoM20.forward_sum_zero`. |
| `DevineMultiplicity.zeta_derivative_vanishes` | At every nontrivial zero of multiplicity at least four, the zeroth through third derivatives of zeta vanish. |
| `DevineMultiplicity.window_bound_of_moments` | Given the asymptotic upper bound for the weighted quadratic sum and its two pointwise lower bounds with vanishing error, every sufficiently high window has at least (b − E)/(b − a) minus an arbitrarily small error as a proportion of its total count. |
| `ZeroMultiplicity.Reflected.physical_moment_from_shift` | If the finite shifted sum at a sharp endpoint differs from its analytic model by at most C on the circle of radius 1/(16L), its real mixed moment of order j differs from the differentiated main term by at most j! C (16L)ʲ, for every positive integer j. The coefficients include orders two and three. |

The written proof identifies these rational moments with averages at the zeros and applies Xu's local inequality on the high-multiplicity stratum. For the twenty bins and four taper degrees it uses a uniform O(T) error on the shift circle for endpoints T/2 ≤ U ≤ 4T. It holds the mollifier and the prime sum fixed when subtracting endpoints. The formal transfer takes this circle error as a hypothesis. Completing the RH-only Lean argument still requires the uniform estimate, the higher-derivative first and Gram moment asymptotics, and their application to the actual weighted counts. Paper, Sections 3–4 (`zero-multiplicities.pdf` in the Zenodo deposit) · Analytic supplement, Theorem 1 (`reflected-moment.pdf` in the Zenodo deposit)

## Reproduction

Use the Lean prefix and compact runtime pinned in the [published replay instructions](https://doi.org/10.5281/zenodo.24639202). Run these commands in the deposit directory using Bash. Set `LEAN_PREFIX` to the Lean installation and `COMPACT_RUNTIME` to the compact runtime directory. The build directory should be fresh.

```bash
build=$(mktemp -d)
deps=$(find "$COMPACT_RUNTIME/deps" -mindepth 1 -maxdepth 1 -type d | LC_ALL=C sort | paste -sd:)
export PATH="$LEAN_PREFIX/bin:$PATH"
export LEAN_PATH="$build:$COMPACT_RUNTIME/interface:$COMPACT_RUNTIME/compat:$deps:$LEAN_PREFIX/lib/lean"
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc

bash check_certificate.sh "$build"
for module in MultiplicityCounting VanishingDetectors ReflectedKernelJets \
    ReflectedFiniteMoment ReflectedShiftTransfer ReflectedCompactIntegral \
    ReflectedConjugation ReflectedIntegratedKernel ReflectedPrincipalAlgebra \
    ReflectedMomentFromShift ReflectedPhysicalMoment; do
  lean -j 1 -o "$build/$module.olean" "$module.lean" || exit 1
done
lean -j 1 ReflectedAxiomAudit.lean
```

The matrix and reflected-moment sources print the axioms used by their principal declarations. The checked reports list `propext`, `Classical.choice` and `Quot.sound`. To regenerate the four rational coefficient and integer factor modules in a temporary directory and compare them with the reviewed files, run the following from the deposit directory.

```bash
regen=$(mktemp -d)
cp generate_certificate.py "$regen/"
python3 "$regen/generate_certificate.py" at-most-three.json
for stem in ZenodoM20Data ZenodoM20GlobalData ZenodoM20LocalData ZenodoM20ImagData; do
  cmp "$regen/$stem.lean" "$stem.lean" || exit 1
done
python3 verify_at_most_three.py
```

The generator independently checks the integer factorizations entry by entry. The standalone Python verifier also evaluates the separate fifteen-coefficient witness from Section 3.
