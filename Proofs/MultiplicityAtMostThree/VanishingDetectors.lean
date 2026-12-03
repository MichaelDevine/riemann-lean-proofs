-- Publication contact: Michael Devine | mike@circumjovial.com | https://circumjovial.com
import Mathlib.Analysis.Analytic.Order
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Zeta23.Statement

/-! The derivative coordinates vanish on the tail counted by the multiplicity certificate. -/
noncomputable section

namespace DevineMultiplicity

/-- At a nontrivial zero of multiplicity at least four, every derivative of order
less than four vanishes. The proof uses the analytic order in the counting function. -/
theorem zeta_derivative_vanishes {z : ℂ} (hz : Zeta23.IsNontrivialZero z)
    (hm : 4 ≤ Zeta23.zeroMult z) {j : ℕ} (hj : j < 4) :
    iteratedDeriv j riemannZeta z = 0 := by
  have hne : z ≠ 1 := by
    intro h
    exact (ne_of_lt hz.2.2) (by rw [h, Complex.one_re])
  have hc : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
    fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
  have ha : AnalyticAt ℂ riemannZeta z := hc.analyticAt (isOpen_compl_singleton.mem_nhds hne)
  have hord : (4 : ℕ∞) ≤ analyticOrderAt riemannZeta z := by
    have hm' : ((4 : ℕ) : ℕ∞) ≤ ((Zeta23.zeroMult z : ℕ) : ℕ∞) := by exact_mod_cast hm
    exact hm'.trans (ENat.natCast_toNat_le_self _)
  exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha (n := 4)).mp hord j hj

end DevineMultiplicity
