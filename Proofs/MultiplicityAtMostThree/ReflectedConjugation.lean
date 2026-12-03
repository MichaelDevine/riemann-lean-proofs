-- Publication contact: Michael Devine | mike@circumjovial.com | https://circumjovial.com
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Tactic

noncomputable section

namespace ZeroMultiplicity.Reflected

open Complex
open scoped ComplexConjugate

/-- The higher derivatives inherit conjugation from zeta itself, including the
totalized Lean derivatives at a singular point. -/
theorem zeta_jet_conj (j : ℕ) (s : ℂ) :
    iteratedDeriv j riemannZeta (conj s) = conj (iteratedDeriv j riemannZeta s) := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    let F := iteratedDeriv j riemannZeta
    have e : F = conj ∘ F ∘ conj := by
      funext z
      simp [F, Function.comp_apply, ih]
    rw [iteratedDeriv_succ]
    change deriv F (conj s) = conj (deriv F s)
    calc
      deriv F (conj s) = deriv (conj ∘ F ∘ conj) (conj s) := by rw [← e]
      _ = conj (deriv F s) := by simp [Function.comp_apply]

/-- Under the critical-line ordinate identity Re rho = 1/2, the reflected
derivative times the reflected mollifier is the conjugate of the physical mark. -/
theorem critical_line_reflection (j : ℕ) (s : ℂ) (hs : s.re = 1/2) (B D : ℂ)
    : iteratedDeriv j riemannZeta (1-s) * conj B * D =
      conj (iteratedDeriv j riemannZeta s * B * conj D) := by
  have hs' : 1 - s = conj s := by
    apply Complex.ext
    · norm_num [hs]
    · simp
  rw [hs', zeta_jet_conj]
  simp

end ZeroMultiplicity.Reflected
