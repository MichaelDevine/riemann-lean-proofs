/- Michael Devine · mike@circumjovial.com · https://circumjovial.com -/
import GramPhysicalRayNodes
import GramUniversalValue

open Complex BHB BHB.MTP
noncomputable section
namespace FortyBoxGram.CubicRays
open FortyBoxGram.Physical FortyBoxGram.Native FortyBoxMarked

theorem unitPolar_nodes (rh : RiemannHypothesis) (l r : Label) (hl : ValidLabel l) (hr : ValidLabel r)
    (i j : ℕ) (wt : Weight) {θ : ℝ} (hθ : 0<θ) (ht : θ<1/2) :
    -DDc radius (unitPolar l r i j θ) = diff (ray (1/1000) (unitPolar l r i j θ)) := by
  have hu : polarLead l r i j θ wt = fun a b c d => (wt.kap1:ℂ)*unitPolar l r i j θ a b c d := by
    funext a b c d
    rw [polarLead,jj_unit,jj_unit,unitPolar,mul_add]
  have hh := polarLead_nodes rh l r hl hr i j wt hθ ht
  have hk : (wt.kap1:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [BHB.Final.one_le_kap1 wt.toHeightWeight])
  rw [hu,DDc_const_mul] at hh
  unfold diff ray at *
  simp_rw [cc_const_mul] at hh
  apply mul_left_cancel₀ hk
  linear_combination hh

#print axioms unitPolar_nodes
end FortyBoxGram.CubicRays
end
