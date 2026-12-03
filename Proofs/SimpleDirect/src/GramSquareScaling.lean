/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramSquareCauchy

open MeasureTheory Filter Topology Complex BHB.MTP
noncomputable section
namespace FortyBoxGram.Native

theorem scaled_edge (f : ℝ → ℂ) (r c : ℝ) :
    (∫ x in (- (c*r))..(c*r), f x) = (c:ℂ)*(∫ x in (-r)..r, f (c*x)) := by
  rw [←Complex.real_smul,intervalIntegral.smul_integral_comp_mul_left,mul_neg]

theorem scaled_square (f : ℂ → ℂ) (r c : ℝ) :
    sqInt (c*r) f = sqInt r (fun z => (c:ℂ)*f ((c:ℂ)*z)) := by
  rw [sqInt_const_mul]
  unfold sqInt
  simp only [scaled_edge _ r c,Complex.ofReal_mul,Complex.ofReal_neg,mul_add,mul_neg,
    ←mul_assoc]
  ring
end FortyBoxGram.Native
end
