/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramRHCrossLimit

open MeasureTheory Filter Topology Complex BHB.MTP Distinct67
open scoped BigOperators Nat Real
noncomputable section
namespace FortyBoxGram.Physical
open FortyBoxMarked Native

def crossLimitC (l r : Label) (i j : ℕ) (θ : ℝ) (e α ν β w : ℂ) : ℂ :=
  (crossLimit l r i j θ e α ν β w Complex.reCLM : ℂ) +
  (crossLimit l r i j θ e α ν β w Complex.imCLM : ℂ)*I

theorem marked_crossSS_complex (rh : RiemannHypothesis) (l r : Label) (hl : ValidLabel l) (hr : ValidLabel r)
    (i j : ℕ) {θ ρ : ℝ} (hθ : 0 < θ) (ht : θ ≤ 1) (hρ : 0 < ρ) (hρl : ρ*θ ≤ 1/100)
    (e α ν β w : ℂ) (he : ‖e‖ ≤ 6*ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ)
    (hβ : ‖β‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) :
    Tendsto (fun T : ℝ => (Real.log T:ℂ)*scaledCross l r i j θ T e α ν β w) atTop
      (nhds (crossLimitC l r i j θ e α ν β w)) := by
  let F := fun T : ℝ => (Real.log T:ℂ)*scaledCross l r i j θ T e α ν β w
  have H := marked_crossSS_tendsto rh l r hl hr i j hθ ht hρ hρl e α ν β w he hα hν hβ hw
  have Hre := (Complex.continuous_ofReal.tendsto _).comp (H Complex.reCLM)
  have Him := (Complex.continuous_ofReal.tendsto _).comp (H Complex.imCLM)
  exact (Hre.add (Him.mul_const I)).congr' (Eventually.of_forall fun T => Complex.re_add_im (F T))

end FortyBoxGram.Physical
end
