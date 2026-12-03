/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramGammaLaw
import GramContourFactors
import GramCircleDominated

open Filter Topology Complex BHB.MTP
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace FortyBoxGram.Native

theorem circle_two_dominated {r : ℝ} (hr : 0<r) (m n : ℕ) {F : ℝ → ℂ → ℂ → ℂ} {G : ℂ → ℂ → ℂ} {K : ℝ}
    (hc : ∀ T : ℝ, Continuous (fun z : ℂ × ℂ => F T z.1 z.2))
    (hk : ∀ᶠ T in atTop, ∀ a b : ℂ, ‖a‖=r → ‖b‖=r → ‖F T a b‖ ≤ K)
    (hp : ∀ a b : ℂ, ‖a‖=r → ‖b‖=r → Tendsto (fun T => F T a b) atTop (nhds (G a b))) :
    Tendsto (fun T => cc r m (fun a => cc r n (F T a))) atTop (nhds (cc r m (fun a => cc r n (G a)))) := by
  apply circle_dominated hr m (K:=K/r^n)
  · exact Eventually.of_forall fun T => continuousOn_cc hr n (hc T).continuousOn
  · filter_upwards [hk] with T ht a ha
    exact norm_cc_le hr n fun b hb => ht a b ha hb
  · intro a ha
    apply circle_dominated hr n (K:=K)
    · exact Eventually.of_forall fun T => ((hc T).comp (continuous_const.prodMk continuous_id)).continuousOn
    · filter_upwards [hk] with T ht b hb
      exact ht a b ha hb
    · exact fun b hb => hp a b ha hb

end FortyBoxGram.Native
namespace FortyBoxGram.Physical
open FortyBoxMarked Native

def gammaGen (l r : Label) (i j : ℕ) (θ T : ℝ) (a b : ℂ) : ℂ :=
  (Real.log T:ℂ) * scaledCross l r i j θ T 0 (a+b) 0 0 a

def gammaMass (g h : FortyBoxMellin.Family) (y L : ℝ) (k t : ℕ) : ℂ :=
  (L:ℂ)*((((μ k:ℝ)*g.taper y k*((μ t:ℝ)*h.taper y t):ℝ):ℂ)*(((k.gcd t:ℕ):ℂ)/((k:ℂ)*(t:ℂ))))

def gammaX (L : ℝ) (k t : ℕ) : ℂ := (Real.log (BHB.M2.aOf k t):ℂ)/(L:ℂ)
def gammaY (L : ℝ) (k t : ℕ) : ℂ := (Real.log (BHB.M2.qOf k t):ℂ)/(L:ℂ)

theorem gamma_finite (l r : Label) (i j : ℕ) (θ T : ℝ) (a b : ℂ) :
    let L := Real.log T
    let y := BHB.ymol θ T
    let g := FortyBoxMellin.marked l (i+1) θ
    let h := FortyBoxMellin.marked r (j+1) θ
    gammaGen l r i j θ T a b =
      ∑ k ∈ Finset.Icc 1 ⌊y⌋₊, ∑ t ∈ Finset.Icc 1 ⌊y⌋₊,
        gammaMass g h y L k t * exp (-a*gammaX L k t-b*gammaY L k t) := by
  dsimp only [gammaGen,scaledCross]
  rw [zero_div,add_div,cross_gamma_logs,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold gammaMass gammaX gammaY
  rw [show -(a/(Real.log T:ℂ))*(Real.log (BHB.M2.aOf k t):ℂ)-
      (b/(Real.log T:ℂ))*(Real.log (BHB.M2.qOf k t):ℂ) =
    -a*((Real.log (BHB.M2.aOf k t):ℂ)/(Real.log T:ℂ))-b*((Real.log (BHB.M2.qOf k t):ℂ)/(Real.log T:ℂ)) by ring]
  ring

theorem gamma_jet_limit (rh : RiemannHypothesis) (l r : Label) (hl : ValidLabel l) (hr : ValidLabel r)
    (i j m n : ℕ) {θ ρ : ℝ} (hθ : 0<θ) (ht : θ≤1) (hρ : 0<ρ) (hρθ : (2*ρ)*θ ≤ 1/100) :
    Tendsto (fun T : ℝ => cc ρ m (fun a => cc ρ n (gammaGen l r i j θ T a))) atTop
      (nhds (cc ρ m (fun a => cc ρ n (fun b => crossLimitC l r i j θ 0 (a+b) 0 0 a)))) := by
  obtain ⟨K,_,hK⟩ := scaled_cross_bounded rh i j hθ ht (mul_pos (by norm_num) hρ) hρθ
  have norms (a b : ℂ) (ha : ‖a‖=ρ) (hb : ‖b‖=ρ) : ‖a+b‖ ≤ 2*ρ := (norm_add_le a b).trans (by rw [ha,hb]; linarith)
  apply circle_two_dominated hρ m n (K:=K)
  · intro T
    simp only [gamma_finite]; fun_prop
  · filter_upwards [hK] with T h a b ha hb
    exact h 0 (a+b) 0 0 a (by simp; positivity) (norms a b ha hb) (by simp; positivity)
      (by simp; positivity) (by rw [ha]; linarith) l r
  · intro a b ha hb
    exact marked_crossSS_complex rh l r hl hr i j hθ ht (mul_pos (by norm_num) hρ) hρθ 0 (a+b) 0 0 a
      (by simp; positivity) (norms a b ha hb) (by simp; positivity) (by simp; positivity) (by rw [ha]; linarith)
end FortyBoxGram.Physical
end
