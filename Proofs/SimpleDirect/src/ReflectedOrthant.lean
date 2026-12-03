/- Michael Devine <mike@circumjovial.com> · https://circumjovial.com
   The two-free-prime term of the Mertens limit, including its indicator
   and cutoff. All integrals are with respect to Lebesgue measure. -/
import PublicLayer046
import ReflectedRadial

noncomputable section
open MeasureTheory Distinct67.WPD.MMAux
namespace FortyBoxMixedMoments

theorem orthant_integrable (G : ℝ × ℝ → ℝ) (hG : Continuous G) {θ : ℝ}
    (hcut : ∀ a b, 0 ≤ a → 0 ≤ b → θ < a+b → G (a,b) = 0) :
    Integrable (fun z : ℝ × ℝ => ind z.1 * ind z.2 * G z) := by
  let B : Set (ℝ × ℝ) := Set.Icc (0,0) (θ,θ)
  have h : Integrable (B.indicator G) :=
    hG.continuousOn.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have e : (fun z : ℝ × ℝ => ind z.1 * ind z.2 * G z) = B.indicator G := by
    funext z
    rcases z with ⟨a,b⟩
    have mem : (a,b) ∈ B ↔ (0 ≤ a ∧ 0 ≤ b) ∧ (a ≤ θ ∧ b ≤ θ) := Iff.rfl
    by_cases hin : (a,b) ∈ B
    · obtain ⟨⟨ha,hb⟩,_⟩ := mem.mp hin
      simp [Set.indicator_of_mem hin, ind_of_nonneg ha, ind_of_nonneg hb]
    · rw [Set.indicator_of_notMem hin]
      by_cases ha : 0 ≤ a
      · by_cases hb : 0 ≤ b
        · have hsum : θ < a+b := by
            by_contra! hle
            exact hin (mem.mpr ⟨⟨ha,hb⟩, by linarith, by linarith⟩)
          simp [hcut a b ha hb hsum]
        · simp [ind_of_neg (lt_of_not_ge hb)]
      · simp [ind_of_neg (lt_of_not_ge ha)]
  rwa [e]

theorem orthant_square (G : ℝ × ℝ → ℝ) (hG : Continuous G) {θ : ℝ} (hθ : 0 ≤ θ)
    (hcut : ∀ a b, 0 ≤ a → 0 ≤ b → θ < a+b → G (a,b) = 0) :
    (∫ z : ℝ × ℝ, ind z.1 * ind z.2 * G z) =
      ∫ a in 0..θ, ∫ b in 0..θ, G (a,b) := by
  have hint := orthant_integrable G hG hcut
  have hprod := integral_prod (fun z : ℝ × ℝ => ind z.1 * ind z.2 * G z) hint
  rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl, hprod]
  have inner (a : ℝ) :
      (∫ b : ℝ, ind a * ind b * G (a,b)) = ind a * ∫ b in 0..θ, G (a,b) := by
    simp_rw [mul_assoc, integral_const_mul]
    by_cases ha : 0 ≤ a
    · rw [integral_ind_mul hθ (fun b hb => hcut a b ha (by linarith) (by linarith))]
    · rw [ind_of_neg (lt_of_not_ge ha), zero_mul, zero_mul]
  simp only [inner]
  apply integral_ind_mul hθ
  intro a ha
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun b hb => ?_),
      intervalIntegral.integral_zero]
  rw [Set.uIcc_of_le hθ] at hb
  exact hcut a b (by linarith) hb.1 (by linarith [hb.1])

theorem orthant_radial (b c : ℕ) (g : ℝ → ℝ) (hg : Continuous g)
    {θ : ℝ} (hθ : 0 ≤ θ) (hg0 : ∀ t, θ ≤ t → g t = 0) :
    (∫ z : ℝ × ℝ, ind z.1 * ind z.2 * (g (z.1+z.2) * (z.2^c*z.1^b))) =
      betaCoef b c * ∫ t in 0..θ, g t * t^(b+c+1) := by
  rw [← squareRadial b c g hg hθ hg0]
  apply orthant_square (fun z => g (z.1+z.2) * (z.2^c*z.1^b)) (by fun_prop) hθ
  intro a v ha hv h
  simp [hg0 _ h.le]

#print axioms orthant_radial
end FortyBoxMixedMoments
end
