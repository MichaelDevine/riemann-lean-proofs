-- Publication contact: Michael Devine | mike@circumjovial.com | https://circumjovial.com
import ReflectedMomentFromShift
import ReflectedConjugation

noncomputable section
namespace ZeroMultiplicity.Reflected

open Metric Set MeasureTheory Complex
open scoped ComplexConjugate

/-- The real mixed moment actually used in the detector covariance. On RH
every zero in the window satisfies hline. S can consist of distinct locations,
using b or d to carry the positive integer multiplicity, or it can index all zeros. -/
theorem physical_moment_from_shift {ι X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {g : X → ℂ} (hg : Integrable g μ)
    (P I : ℂ) {p J x : X → ℂ} (hp : Continuous p) (hJ : Continuous J) (hx : Continuous x)
    (S : Finset ι) (b d ρ : ι → ℂ) (hline : ∀ i ∈ S, (ρ i).re = 1/2)
    {L C : ℝ} (hL : 1 ≤ L) (A : ℂ)
    (hbound : ∀ a ∈ sphere (0 : ℂ) (1 / (16*L)),
      ‖shiftedFinite S (fun i => conj (b i)*d i) (fun i => 1-ρ i) a -
        A * ∫ t, g t * kernel P I (p t) (J t) (x t) ((L : ℂ)*a) ∂μ‖ ≤ C)
    (j : ℕ) (hj : 0 < j) :
    |(∑ i ∈ S, iteratedDeriv j riemannZeta (ρ i) * b i * conj (d i)).re -
       (A*(L : ℂ)^j * ∫ t, g t * momentCoeff j P I (p t) (J t) (x t) ∂μ).re| ≤
       (j.factorial : ℝ)*C*(16*L)^j := by
  have hpos : 0 < L := by linarith
  have hn : ∀ i ∈ S, ∀ a ∈ closedBall (0 : ℂ) (1/(16*L)), (1-ρ i) + a ≠ 1 := by
    intro i hi a ha he
    have hab : ‖a‖ ≤ 1/(16*L) := by simpa [mem_closedBall, dist_zero_right] using ha
    have har : a.re ≤ ‖a‖ := (le_abs_self _).trans (Complex.abs_re_le_norm a)
    have hr : 1/(16*L) ≤ 1/16 := by
      apply one_div_le_one_div_of_le (by norm_num)
      linarith
    have he' := congrArg Complex.re he
    simp only [add_re, sub_re, one_re, hline i hi] at he'
    linarith
  have hv := reflected_moment_from_shift hg P I hp hJ hx S
    (fun i => conj (b i)*d i) (fun i => 1-ρ i) hpos A hn hbound j hj
  have eq : (∑ i ∈ S, (conj (b i)*d i)*iteratedDeriv j riemannZeta (1-ρ i)) =
      conj (∑ i ∈ S, iteratedDeriv j riemannZeta (ρ i)*b i*conj (d i)) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← critical_line_reflection j (ρ i) (hline i hi) (b i) (d i)]
    ring
  rw [eq] at hv
  simpa only [sub_re, conj_re] using (Complex.abs_re_le_norm _).trans hv

end ZeroMultiplicity.Reflected
