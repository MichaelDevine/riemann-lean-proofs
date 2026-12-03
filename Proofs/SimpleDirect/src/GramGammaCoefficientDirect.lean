/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramGammaMoments
open Filter Topology Complex BHB.MTP
open scoped BigOperators Nat Real
noncomputable section
namespace FortyBoxGram.Native

theorem cc_pair_exp (r : ℝ) (hr : 0<r) (n : ℕ) (m a x y : ℂ) :
    cc r n (fun b => m*exp (-a*x-b*y)) = m*exp (-a*x)*((-y)^n/(n ! : ℂ)) := by
  have he (b : ℂ) : m*exp (-a*x-b*y)=(m*exp (-a*x))*exp ((-y)*b) := by
    rw [show -a*x-b*y = (-a*x)+(-y)*b by ring,exp_add]; ring
  simp only [he,cc_const_mul,cc_exp hr]

theorem two_cc_exp_sum {U V : Type*} (s : Finset U) (t : Finset V) (r : ℝ) (hr : 0<r)
    (m n : ℕ) (M X Y : U → V → ℂ) :
    cc r m (fun a => cc r n (fun b => ∑ k ∈ s, ∑ j ∈ t,
      M k j*exp (-a*X k j-b*Y k j))) =
      ∑ k ∈ s, ∑ j ∈ t, M k j*((-X k j)^m/(m ! : ℂ))*((-Y k j)^n/(n ! : ℂ)) := by
  let Q := fun (a : ℂ) (k j) => M k j * exp (-a*X k j) * ((-Y k j)^n/(n ! : ℂ))
  have inner (a : ℂ) : cc r n (fun b => ∑ k ∈ s, ∑ j ∈ t, M k j*exp (-a*X k j-b*Y k j)) =
      ∑ k ∈ s, ∑ j ∈ t, Q a k j := by
    rw [cc_finset_sum hr n s (fun k _ => (by fun_prop : Continuous (fun b : ℂ => ∑ j ∈ t, M k j*exp (-a*X k j-b*Y k j))).continuousOn)]
    apply Finset.sum_congr rfl
    intro k _
    rw [cc_finset_sum hr n t (fun j _ => (by fun_prop : Continuous (fun b : ℂ => M k j*exp (-a*X k j-b*Y k j))).continuousOn)]
    exact Finset.sum_congr rfl fun j _ => cc_pair_exp r hr n _ _ _ _
  simp only [inner]
  rw [cc_finset_sum hr m s (fun k _ => (by dsimp [Q]; fun_prop : Continuous (fun a : ℂ => ∑ j ∈ t, Q a k j)).continuousOn)]
  apply Finset.sum_congr rfl
  intro k _
  rw [cc_finset_sum hr m t (fun j _ => (by dsimp [Q]; fun_prop : Continuous (fun a : ℂ => Q a k j)).continuousOn)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he (a : ℂ) : Q a k j=(M k j*((-Y k j)^n/(n ! : ℂ)))*exp ((-X k j)*a) := by
    dsimp [Q]; rw [show -a*X k j = (-X k j)*a by ring]; ring
  simp only [he,cc_const_mul,cc_exp hr]; ring
end FortyBoxGram.Native
namespace FortyBoxGram.Physical
open FortyBoxMarked Native

def gammaCoeff (l r : Label) (i j m n : ℕ) (θ T : ℝ) : ℂ :=
  let L := Real.log T
  let y := BHB.ymol θ T
  ∑ k ∈ Finset.Icc 1 ⌊y⌋₊, ∑ t ∈ Finset.Icc 1 ⌊y⌋₊,
    gammaMass (FortyBoxMellin.marked l (i+1) θ) (FortyBoxMellin.marked r (j+1) θ) y L k t *
      ((-gammaX L k t)^m/(m ! : ℂ))*((-gammaY L k t)^n/(n ! : ℂ))

/-- RH asymptotic for every individual normalized monomial in the gamma
coprime-log bracket, for two independent physical marked tapers. -/
theorem marked_gamma_moment_tendsto (rh : RiemannHypothesis) (l r : Label) (hl : ValidLabel l) (hr : ValidLabel r)
    (i j m n : ℕ) {θ ρ : ℝ} (hθ : 0<θ) (ht : θ≤1) (hρ : 0<ρ) (hρθ : (2*ρ)*θ ≤ 1/100) :
    Tendsto (gammaCoeff l r i j m n θ) atTop
      (nhds (cc ρ m (fun a => cc ρ n (fun b => crossLimitC l r i j θ 0 (a+b) 0 0 a)))) := by
  apply (gamma_jet_limit rh l r hl hr i j m n hθ ht hρ hρθ).congr'
  apply Eventually.of_forall
  intro T
  let L := Real.log T
  let y := BHB.ymol θ T
  let s := Finset.Icc 1 ⌊y⌋₊
  let g := FortyBoxMellin.marked l (i+1) θ
  let h := FortyBoxMellin.marked r (j+1) θ
  let M := gammaMass g h y L
  let X := gammaX L
  let Y := gammaY L
  let f : ℂ → ℂ → ℂ := fun a b => ∑ k ∈ s, ∑ t ∈ s, M k t*exp (-a*X k t-b*Y k t)
  have heq : gammaGen l r i j θ T = f := funext fun a => funext fun b => gamma_finite l r i j θ T a b
  have H := two_cc_exp_sum s s ρ hρ m n M X Y
  change cc ρ m (fun a => cc ρ n (gammaGen l r i j θ T a)) = gammaCoeff l r i j m n θ T
  rw [heq]
  exact H
end FortyBoxGram.Physical
end
