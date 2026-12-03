/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Exact variance of each genuine single-letter taper for every positive dilation. -/
import MixedPairDilation
import MixedPhysicalCells

noncomputable section
open MeasureTheory
namespace FortyBoxPhysicalWords

def varianceQ (c : ℕ) : ℚ :=
  if c%2=0 then M40Mixed.cm c 1 else
    40*M40Mixed.cm c 2 - (((c/2:ℕ):ℚ)+M40Ordinary.center (c/2))*M40Mixed.cm c 1

theorem varianceQ_eq (c : ℕ) : varianceQ c = M40Ordinary.norm c := by
  by_cases h : c%2=0 <;>
    norm_num [varianceQ,M40Ordinary.norm,M40Ordinary.moment,M40Mixed.cm,M40Mixed.mono,h,List.range_succ] <;> ring

theorem interval_variance (c : ℕ) :
    (∫ t in left c..right c, t*(affine c t)^2)=(M40Ordinary.norm c:ℝ) := by
  rw [← varianceQ_eq]
  by_cases h : c%2=0
  · rw [varianceQ,if_pos h,← physical_cm]
    apply intervalIntegral.integral_congr
    intro x _; simp [affine,h]
  · let B : ℝ := ((c/2:ℕ):ℝ)+(M40Ordinary.center (c/2):ℝ)
    have e (t : ℝ) : t*(affine c t)^2 = 40*(affine c t*t^2)-B*(affine c t*t^1) := by
      simp [B,affine,h]; ring
    simp_rw [e]
    have ci (p : ℕ) : Continuous (fun t=>affine c t*t^p) := (affine_continuous c).mul (continuous_id.pow p)
    rw [intervalIntegral.integral_sub (f:=fun t=>(40:ℝ)*(affine c t*t^2)) (g:=fun t=>B*(affine c t*t^1))
      ((continuous_const.mul (ci _)).intervalIntegrable _ _) ((continuous_const.mul (ci _)).intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const_mul,physical_cm,varianceQ,if_neg h,Rat.cast_sub,Rat.cast_mul,
      Rat.cast_natCast,Rat.cast_add,Rat.cast_ofNat,B]

theorem scaled_variance {ψ : ℝ} (hψ : 0<ψ) (c : ℕ) :
    (∫ t in Set.Ici (0:ℝ), t*(scaled ψ c t)^2)=(M40Ordinary.norm c:ℝ) := by
  have e t : t*(scaled ψ c t)^2 = scaled ψ c t*(t*scaled ψ c t) := by ring
  simp_rw [e]
  change (∫ t in Set.Ici (0:ℝ), ψ⁻¹*taper c (t/ψ)*(t*scaled ψ c t))=_
  rw [bin_dilation c hψ (fun t=>t*scaled ψ c t),← interval_variance]
  apply intervalIntegral.integral_congr_ae
  have ae : ∀ᵐ x ∂(volume:Measure ℝ), x ≠ right c := by rw [ae_iff]; simpa only [not_not,Set.ofPred_eq_eq_singleton] using measure_singleton (μ:=volume) (right c)
  filter_upwards [ae] with x hne hx
  have hab : left c≤right c := by unfold left right; linarith
  rw [Set.uIoc_of_le hab] at hx
  have hin : x ∈ Set.Ico (left c) (right c) := ⟨hx.1.le, lt_of_le_of_ne hx.2 hne⟩
  simp only [scaled,mul_div_cancel_left₀ _ hψ.ne',taper,Set.indicator_of_mem hin]
  field_simp <;> ring

theorem taper_variance (c : ℕ) :
    (∫ t in Set.Ici (0:ℝ), t*(taper c t)^2)=(M40Ordinary.norm c:ℝ) := by
  simpa [scaled] using scaled_variance (ψ:=1) one_pos c

#print axioms scaled_variance
end FortyBoxPhysicalWords
end
