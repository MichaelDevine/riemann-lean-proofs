-- Publication contact: Michael Devine | mike@circumjovial.com | https://circumjovial.com
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section

namespace ZeroMultiplicity.Reflected

open Set
open scoped Topology

/-- The finite set may index ordinates with repetitions: all multiplicity factors,
mollifiers and reflected prime values enter through the complex coefficient. -/
def shiftedFinite {ι : Type*} (S : Finset ι) (w z : ι → ℂ) (a : ℂ) : ℂ :=
  ∑ i ∈ S, w i * riemannZeta (z i + a)

private theorem smooth_zeta_at {v : ℂ} (hv : v ≠ 1) (j : ℕ) :
    ContDiffAt ℂ j riemannZeta v := by
  have hd : DifferentiableOn ℂ riemannZeta {s : ℂ | s ≠ 1} :=
    fun _ hs => (differentiableAt_riemannZeta hs).differentiableWithinAt
  exact (hd.analyticAt (isOpen_ne.mem_nhds hv)).contDiffAt

theorem shiftedFinite_jet {ι : Type*} (S : Finset ι) (w z : ι → ℂ)
    (hz : ∀ i ∈ S, z i ≠ 1) (j : ℕ) :
    iteratedDeriv j (shiftedFinite S w z) 0 =
      ∑ i ∈ S, w i * iteratedDeriv j riemannZeta (z i) := by
  unfold shiftedFinite
  have hs : ∀ i ∈ S, ContDiffAt ℂ j (fun a : ℂ => w i * riemannZeta (z i + a)) 0 := by
    intro i hi
    apply contDiffAt_const.mul
    have houter : ContDiffAt ℂ j riemannZeta (z i + (0 : ℂ)) := by
      rw [add_zero]
      exact smooth_zeta_at (hz i hi) j
    exact houter.comp (0 : ℂ) (contDiffAt_const.add contDiffAt_id)
  rw [iteratedDeriv_fun_sum hs]
  apply Finset.sum_congr rfl
  intro i hi
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_add]
  simp

end ZeroMultiplicity.Reflected
