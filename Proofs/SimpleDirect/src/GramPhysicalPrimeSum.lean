/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramPhysicalMertens

open MeasureTheory Filter Topology
open Distinct67 Distinct67.WPB.MB
open scoped BigOperators
noncomputable section
namespace FortyBoxGram.Physical

def pulseAmplitude {d : ℕ} (θ : ℝ) (s t : Finset (Fin d))
    (A Q : ℝ → ℂ) (K : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  K x * ∫ v in (0:ℝ)..max 0 (min (remLog θ s x) (remLog θ t x)),
    A (remLog θ s x-v)*Q (remLog θ t x-v)

/-- The exponent shift in prime Mertens is literal: b=r+2 in the
original marked integer weights, b-1=r+1 against ordinary Lebesgue
measure. No factorial or conjugation is introduced by prime sampling. -/
theorem prime_sum_eq_msum {d : ℕ} (θ T : ℝ) (hT : 1 < T) (s t : Finset (Fin d))
    (r : Fin d → ℕ) (A Q : ℝ → ℂ) (K : (Fin d → ℝ) → ℂ) (proj : ℂ →L[ℝ] ℝ) :
    (∑ p ∈ distinctPrimeTuples d (T^θ), (∏ i, (un T (p i))^(r i+2)/(p i:ℝ))*
      proj (pulseAmplitude θ s t A Q K (fun i => un T (p i)))) =
    (Real.log T)⁻¹^d * msum d (fun x => proj (primeIntegrand θ s t r A Q K x)) (T^θ) T := by
  rw [msum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  let x := fun i => un T (p i)
  have hx (i : Fin d) : 0 ≤ x i := div_nonneg (Real.log_natCast_nonneg _) (Real.log_pos hT).le
  have hproj : proj (primeIntegrand θ s t r A Q K x) =
      (∏ i, (x i)^(r i+1))*proj (pulseAmplitude θ s t A Q K x) := by
    let w := ∏ i, (x i)^(r i+1)
    have he : primeIntegrand θ s t r A Q K x = w • pulseAmplitude θ s t A Q K x := by
      simp only [primeIntegrand,pulseAmplitude,w,Complex.real_smul,mul_assoc,max_eq_right (hx _)]
    rw [he,map_smul]; rfl
  change _ = (Real.log T)⁻¹^d*((∏ i, Real.log (p i)/p i)*proj (primeIntegrand θ s t r A Q K x))
  rw [hproj]
  have h1 : (Real.log T)⁻¹^d = ∏ _i : Fin d, (Real.log T)⁻¹ := by simp
  rw [h1,←mul_assoc,←mul_assoc,←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
  apply congrArg (· * proj (pulseAmplitude θ s t A Q K x))
  refine Finset.prod_congr rfl fun i _ => ?_
  change (x i)^(r i+2)/(p i:ℝ) =
    ((Real.log T)⁻¹*(Real.log (p i)/p i))*(x i)^(r i+1)
  rw [show r i+2=(r i+1)+1 by omega,pow_succ]
  dsimp only [x,un]; ring

theorem physical_prime_sum_tendsto {d : ℕ} (θ : ℝ) (s t : Finset (Fin d)) (r : Fin d → ℕ)
    (hc : ∀ i, i ∈ s ∨ i ∈ t) {A Q : ℝ → ℂ} {K : (Fin d → ℝ) → ℂ}
    (hA : Continuous A) (hQ : Continuous Q) (hK : Continuous K) (proj : ℂ →L[ℝ] ℝ) :
    Tendsto (fun T : ℝ =>
        ∑ p ∈ distinctPrimeTuples d (T^θ), (∏ i, (un T (p i))^(r i+2)/(p i:ℝ))*
          proj (pulseAmplitude θ s t A Q K (fun i => un T (p i)))) atTop
      (nhds (∫ x in Set.Ici (0 : Fin d → ℝ), proj (primeIntegrand θ s t r A Q K x))) := by
  apply (primeIntegrand_mertens θ s t r hc hA hQ hK proj proj.continuous (map_zero proj)).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  exact (prime_sum_eq_msum θ T hT s t r A Q K proj).symm

end FortyBoxGram.Physical
end
