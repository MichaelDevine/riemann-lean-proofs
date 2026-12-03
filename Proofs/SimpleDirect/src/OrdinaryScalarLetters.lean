/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Orthogonality and the one-prime deletion integral for the native forty
   boxes and their centered affine partners. -/
import MixedLetterVariance

noncomputable section
open MeasureTheory
namespace FortyBoxPhysicalWords

def density (ψ : ℝ) (a : ℕ) (x : ℝ) := x*scaled ψ a x
def crossDensity (ψ : ℝ) (a b : ℕ) (x : ℝ) := x*scaled ψ a x*scaled ψ b x
def nativeCov (a b : ℕ) : ℚ := if a=b then M40Ordinary.norm a else 0

theorem cm_deletion (c : ℕ) : M40Mixed.cm c 1 = M40Ordinary.deletionMoment c := by
  by_cases h : c%2=0 <;>
    norm_num [M40Mixed.cm,M40Mixed.mono,M40Ordinary.deletionMoment,M40Ordinary.moment,h,List.range_succ] <;> ring

theorem scaled_deletion {ψ : ℝ} (hψ : 0<ψ) (c : ℕ) :
    (∫ x in Set.Ici (0:ℝ), density ψ c x) = ψ*(M40Ordinary.deletionMoment c:ℝ) := by
  unfold density scaled
  simp_rw [mul_comm _ (ψ⁻¹*taper c (_/ψ))]
  rw [bin_dilation c hψ (fun t=>t)]
  have e (t : ℝ) : affine c t*(ψ*t) = ψ*(affine c t*t^1) := by ring
  simp_rw [e,intervalIntegral.integral_const_mul,physical_cm,cm_deletion]

theorem centered_deletion (c : ℕ) (h : c%2≠0) : M40Ordinary.deletionMoment c=0 := by
  simp [M40Ordinary.deletionMoment,h,M40Ordinary.centered]

theorem cross_disjoint {a b : ℕ} (h : a/2≠b/2) (t : ℝ) : taper a t * taper b t = 0 := by
  by_contra H
  have ha:=supports a t (left_ne_zero_of_mul H)
  have hb:=supports b t (right_ne_zero_of_mul H)
  rcases lt_or_gt_of_ne h with h|h
  · have hab : ((a/2:ℕ):ℝ)+1≤((b/2:ℕ):ℝ) := by exact_mod_cast h
    unfold left right at ha hb; linarith
  · have hab : ((b/2:ℕ):ℝ)+1≤((a/2:ℕ):ℝ) := by exact_mod_cast h
    unfold left right at ha hb; linarith

theorem even_odd_cross {a b : ℕ} (h : a/2=b/2) (ha : a%2=0) (t : ℝ) :
    taper a t * taper b t = taper b t := by
  have hl : left a=left b := by simp [left,h]
  have hr : right a=right b := by simp [right,h]
  by_cases ht : t∈Set.Ico (left b) (right b) <;> simp [taper,hl,hr,ht,affine,ha]

theorem scaled_centered_cross {ψ : ℝ} (hψ : 0<ψ) {a b : ℕ}
    (h : a/2=b/2) (ha : a%2=0) (hb : b%2≠0) :
    (∫ x in Set.Ici (0:ℝ), crossDensity ψ a b x)=0 := by
  have e (x : ℝ) : crossDensity ψ a b x = ψ⁻¹*density ψ b x := by
    unfold crossDensity density scaled
    linear_combination (x * ψ⁻¹^2) * (even_odd_cross h ha (x/ψ))
  simp_rw [e,integral_const_mul,scaled_deletion hψ b,centered_deletion b hb]
  simp

theorem scaled_cov {ψ : ℝ} (hψ : 0<ψ) (a b : ℕ) :
    (∫ x in Set.Ici (0:ℝ), crossDensity ψ a b x)=(nativeCov a b:ℝ) := by
  by_cases e : a=b
  · subst b
    simpa only [crossDensity,← mul_assoc,pow_two,nativeCov,ite_true] using scaled_variance hψ a
  · rw [nativeCov,if_neg e,Rat.cast_zero]
    by_cases h : a/2=b/2
    · by_cases ha : a%2=0
      · exact scaled_centered_cross hψ h ha (by omega)
      · have he (x : ℝ) : crossDensity ψ a b x=crossDensity ψ b a x := by unfold crossDensity; ring
        simp_rw [he]
        exact scaled_centered_cross hψ h.symm (by omega) ha
    · have z (x : ℝ) : crossDensity ψ a b x=0 := by
        unfold crossDensity scaled
        linear_combination (x * ψ⁻¹^2) * (cross_disjoint h (x/ψ))
      simp [z]

def binSet (ψ : ℝ) (a : ℕ) := Set.Ico (ψ*left a) (ψ*right a)
def scaledPoly (ψ : ℝ) (a : ℕ) (x : ℝ) := ψ⁻¹*affine a (x/ψ)
theorem scaledPc (ψ : ℝ) (a : ℕ) : Continuous (scaledPoly ψ a) :=
  continuous_const.mul ((affine_continuous _).comp (continuous_id.div_const _))

theorem scaled_ind {ψ : ℝ} (hψ : 0<ψ) (a : ℕ) (x : ℝ) :
    scaled ψ a x = (binSet ψ a).indicator (scaledPoly ψ a) x := by
  have he : x/ψ∈Set.Ico (left a) (right a) ↔ x∈binSet ψ a := by
    simp only [binSet,Set.mem_Ico,le_div_iff₀ hψ,div_lt_iff₀ hψ,mul_comm _ ψ]
  by_cases h : x∈binSet ψ a <;>
    simp [scaled,taper,scaledPoly,Set.indicator_apply,he,h]

theorem density_int {ψ : ℝ} (hψ : 0<ψ) (a : ℕ) : Integrable (density ψ a) := by
  have E : density ψ a=(binSet ψ a).indicator (fun x => x*scaledPoly ψ a x) := by
    funext x
    by_cases h : x∈binSet ψ a <;> simp [density,scaled_ind hψ,Set.indicator_apply,h]
  rw [E]
  exact (((continuous_id.mul (scaledPc ψ a)).continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)).integrable_indicator measurableSet_Ico

theorem crossDensity_int {ψ : ℝ} (hψ : 0<ψ) (a b : ℕ) : Integrable (crossDensity ψ a b) := by
  have E : crossDensity ψ a b=(binSet ψ a ∩ binSet ψ b).indicator
      (fun x => x*scaledPoly ψ a x*scaledPoly ψ b x) := by
    funext x
    by_cases h : x∈binSet ψ a <;> by_cases k : x∈binSet ψ b <;>
      simp [crossDensity,scaled_ind hψ,Set.indicator_apply,h,k]
  rw [E]
  exact ((((continuous_id.mul (scaledPc ψ a)).mul (scaledPc ψ b)).continuousOn.integrableOn_Icc.mono_set
    ((Set.inter_subset_left).trans Set.Ico_subset_Icc_self))).integrable_indicator (measurableSet_Ico.inter measurableSet_Ico)

#print axioms scaled_cov
end FortyBoxPhysicalWords
end
