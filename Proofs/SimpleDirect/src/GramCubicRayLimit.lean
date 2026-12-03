/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   The eight-ray cubic rule is stable under the physical polydisc limit. -/
import GramCubicRayAlgebra
import GramCubicContour

noncomputable section
open Complex Filter Topology BHB.MTP FortyBoxGram.Native
namespace FortyBoxGram.CubicRays

def ray (τ : ℝ) (F : ℂ → ℂ → ℂ → ℂ → ℂ) (A B C : ℂ) :=
  cc τ 3 (fun z => F ((A+B)*z) (B*z) (C*z) (B*z))

theorem ray_convergence {r τ : ℝ} (hτ : 0 < τ) {F : ℝ → ℂ → ℂ → ℂ → ℂ → ℂ}
    {G : ℂ → ℂ → ℂ → ℂ → ℂ} {K : ℝ}
    (hc : ∀ᶠ T in atTop, PolyCont r (F T))
    (hk : ∀ᶠ T in atTop, ∀ a b c d : ℂ, ‖a‖ ≤ r → ‖b‖ ≤ r → ‖c‖ ≤ r → ‖d‖ ≤ r → ‖F T a b c d‖ ≤ K)
    (hp : ∀ a b c d : ℂ, ‖a‖ ≤ r → ‖b‖ ≤ r → ‖c‖ ≤ r → ‖d‖ ≤ r →
      Tendsto (fun T => F T a b c d) atTop (𝓝 (G a b c d)))
    (A B C : ℂ) (hab : ‖A+B‖*τ ≤ r) (hb : ‖B‖*τ ≤ r) (hC : ‖C‖*τ ≤ r) :
    Tendsto (fun T => ray τ (F T) A B C) atTop (𝓝 (ray τ G A B C)) := by
  have inside (z : ℂ) (hz : ‖z‖=τ) : ‖(A+B)*z‖ ≤ r ∧ ‖B*z‖ ≤ r ∧ ‖C*z‖ ≤ r := by
    simpa only [norm_mul,hz] using And.intro hab (And.intro hb hC)
  unfold ray
  apply circle_dominated hτ 3 (K:=K)
  · filter_upwards [hc] with T h
    have hc' : Continuous (fun z : ℂ => ((A+B)*z, B*z, C*z, B*z)) := by fun_prop
    apply h.comp hc'.continuousOn
    intro z hz
    have ⟨h1,h2,h3⟩ := inside z (by simpa using hz)
    exact ⟨h1,h2,h3,h2⟩
  · filter_upwards [hk] with T h z hz
    have ⟨h1,h2,h3⟩ := inside z hz
    exact h _ _ _ _ h1 h2 h3 h2
  · intro z hz
    have ⟨h1,h2,h3⟩ := inside z hz
    exact hp _ _ _ _ h1 h2 h3 h2

theorem nodes_limit {F : ℝ → ℂ → ℂ → ℂ → ℂ → ℂ} {G : ℂ → ℂ → ℂ → ℂ → ℂ} {K : ℝ}
    (hc : ∀ᶠ T in atTop, PolyCont (1/50) (F T))
    (hk : ∀ᶠ T in atTop, ∀ a b c d : ℂ, ‖a‖ ≤ 1/50 → ‖b‖ ≤ 1/50 → ‖c‖ ≤ 1/50 → ‖d‖ ≤ 1/50 → ‖F T a b c d‖ ≤ K)
    (hp : ∀ a b c d : ℂ, ‖a‖ ≤ 1/50 → ‖b‖ ≤ 1/50 → ‖c‖ ≤ 1/50 → ‖d‖ ≤ 1/50 →
      Tendsto (fun T => F T a b c d) atTop (𝓝 (G a b c d)))
    (he : ∀ᶠ T in atTop, -DDc (1/50) (F T) = diff (ray (1/1000) (F T))) :
    -DDc (1/50) G = diff (ray (1/1000) G) := by
  have hl := (ddc_dominated (by norm_num : 0 < (1/50:ℝ)) hc hk hp).neg
  have H (A B C : ℕ) (hA : A ≤ 2) (hB : B ≤ 5) (hC : C ≤ 9) :
      Tendsto (fun T => ray (1/1000) (F T) A B C) atTop (𝓝 (ray (1/1000) G A B C)) := by
    apply ray_convergence (by norm_num) hc hk hp
    · rw [←Nat.cast_add,Complex.norm_natCast]
      have h : A+B ≤ 7 := by omega
      have : (A+B:ℝ) ≤ 7 := by exact_mod_cast h
      push_cast; linarith
    · rw [Complex.norm_natCast]
      have : (B:ℝ) ≤ 5 := by exact_mod_cast hB
      linarith
    · rw [Complex.norm_natCast]
      have : (C:ℝ) ≤ 9 := by exact_mod_cast hC
      linarith
  have tr : Tendsto (fun T => diff (ray (1/1000) (F T))) atTop (𝓝 (diff (ray (1/1000) G))) := by
    unfold diff
    simpa only [Nat.cast_ofNat,Nat.cast_one] using (((((((H 2 5 9 (by decide) (by decide) (by decide)).sub (H 1 5 9 (by decide) (by decide) (by decide))).sub
      (H 2 4 9 (by decide) (by decide) (by decide))).add (H 1 4 9 (by decide) (by decide) (by decide))).sub
      (H 2 5 8 (by decide) (by decide) (by decide))).add (H 1 5 8 (by decide) (by decide) (by decide))).add
      (H 2 4 8 (by decide) (by decide) (by decide))).sub (H 1 4 8 (by decide) (by decide) (by decide))
  exact tendsto_nhds_unique (hl.congr' he) tr

#print axioms nodes_limit
end FortyBoxGram.CubicRays
end
