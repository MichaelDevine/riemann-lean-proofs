/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Two-coordinate sharp box change of variables, valid for any continuous physical integrand. -/
import MixedPhysicalBin
import MixedNativeKernels

noncomputable section
open MeasureTheory Filter Topology Distinct67
open scoped BigOperators
namespace FortyBoxPhysicalWords

def scaled (ψ : ℝ) (a : ℕ) (x : ℝ) := ψ⁻¹ * taper a (x/ψ)

theorem scaled_support {ψ : ℝ} (hψ : 0<ψ) (a : ℕ) (x : ℝ) (h : scaled ψ a x ≠ 0) :
    ψ*left a ≤ x ∧ x < ψ*right a := by
  have k := supports a (x/ψ) (right_ne_zero_of_mul h)
  simpa only [le_div_iff₀ hψ,div_lt_iff₀ hψ,mul_comm (left a) ψ,mul_comm (right a) ψ] using k

theorem scaled_full (ψ : ℝ) (hψ : 0<ψ) (a : ℕ) (H : ℝ → ℝ) :
    (∫ x, scaled ψ a x*H x) = ∫ t in left a..right a, affine a t*H (ψ*t) := by
  rw [← bin_dilation a hψ H,← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  by_cases h : 0≤t
  · rw [Set.indicator_of_mem (show t∈Set.Ici 0 from h)]
    rfl
  · rw [Set.indicator_of_notMem (show t∉Set.Ici 0 from h)]
    by_cases k : scaled ψ a t=0
    · simp [k]
    · exact False.elim (h ((mul_nonneg hψ.le (by unfold left; positivity)).trans ((scaled_support hψ a t k).1)))

theorem scaledIntegrable {ψ : ℝ} (hψ : 0<ψ) (a b : ℕ) {H : ℝ×ℝ → ℝ} (hH : Continuous H) :
    Integrable (fun z : ℝ×ℝ => scaled ψ a z.1*scaled ψ b z.2*H z) := by
  let I (c : ℕ) := Set.Ico (ψ*left c) (ψ*right c)
  let R := I a ×ˢ I b
  let G := fun z : ℝ×ℝ => (ψ⁻¹*affine a (z.1/ψ))*(ψ⁻¹*affine b (z.2/ψ))*H z
  have cg : Continuous G := by
    exact ((continuous_const.mul ((affine_continuous _).comp (continuous_fst.div_const _))).mul
      (continuous_const.mul ((affine_continuous _).comp (continuous_snd.div_const _)))).mul hH
  have Rm : MeasurableSet R := measurableSet_Ico.prod measurableSet_Ico
  have incl : R ⊆ Set.Icc (ψ*left a,ψ*left b) (ψ*right a,ψ*right b) := fun z hz =>
    ⟨⟨hz.1.1,hz.2.1⟩,⟨hz.1.2.le,hz.2.2.le⟩⟩
  have ig : Integrable (R.indicator G) := (cg.continuousOn.integrableOn_Icc.mono_set incl).integrable_indicator Rm
  have mem (i : ℕ) (x : ℝ) : x/ψ ∈ Set.Ico (left i) (right i) ↔ x∈I i := by
    simp only [I,Set.mem_Ico,le_div_iff₀ hψ,div_lt_iff₀ hψ,mul_comm _ ψ]
  convert ig using 1
  funext z
  by_cases ha : z.1 ∈ I a
  · by_cases hb : z.2 ∈ I b
    · rw [Set.indicator_of_mem (show z∈R from ⟨ha,hb⟩)]
      simp [G,scaled,taper,Set.indicator_of_mem ((mem _ _).mpr ha),Set.indicator_of_mem ((mem _ _).mpr hb)]
    · rw [Set.indicator_of_notMem (show z∉R from fun k=>hb k.2)]
      have e : scaled ψ b z.2=0 := by by_contra hn; exact hb (scaled_support hψ b _ hn)
      rw [e,mul_zero,zero_mul]
  · rw [Set.indicator_of_notMem (show z∉R from fun k=>ha k.1)]
    have e : scaled ψ a z.1=0 := by by_contra hn; exact ha (scaled_support hψ a _ hn)
    rw [e,zero_mul,zero_mul]

theorem double_dilation {ψ : ℝ} (hψ : 0<ψ) (a b : ℕ) {H : ℝ×ℝ → ℝ} (hH : Continuous H) :
    (∫ z : ℝ×ℝ, scaled ψ a z.1*scaled ψ b z.2*H z) =
      ∫ x in left a..right a, affine a x*∫ y in left b..right b, affine b y*H (ψ*x,ψ*y) := by
  have ig := scaledIntegrable hψ a b hH
  rw [show (volume:Measure (ℝ×ℝ)) = (volume:Measure ℝ).prod volume from rfl,
    integral_prod _ ig]
  have ex (x : ℝ) : (∫ y, scaled ψ a x*scaled ψ b y*H (x,y)) =
      scaled ψ a x*(∫ y in left b..right b, affine b y*H (x,ψ*y)) := by
    simp_rw [mul_assoc,integral_const_mul]
    rw [scaled_full ψ hψ b (fun y => H (x,y))]
  simp_rw [ex]
  exact scaled_full ψ hψ a _

#print axioms double_dilation
end FortyBoxPhysicalWords
end
