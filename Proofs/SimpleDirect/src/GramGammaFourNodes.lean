/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   The native four gamma nodes exactly reproduce the physical cubic bracket. -/
import GramGammaRayLimit
open Filter Topology Complex BHB.MTP
open scoped BigOperators Nat Real
noncomputable section
namespace FortyBoxGram.Physical
open FortyBoxMarked Native

def atomMap (l r : Label) (i j : ℕ) (θ T : ℝ) : (ℂ→ℂ→ℂ) →ₗ[ℂ] ℂ where
  toFun := atoms l r i j θ T
  map_add' f g := by simp [atoms,mul_add,Finset.sum_add_distrib]
  map_smul' k f := by simp [atoms,Finset.mul_sum,mul_left_comm]

def atomJet (d : BrMon) (x y : ℂ) := (-x)^d.m/(d.m.factorial:ℂ)*((-y)^d.n/(d.n.factorial:ℂ))
def bracket (x y : ℂ) := (x*y+(1-y)*(1-x))*((1-x-y)/2)-(1-x-y)^3/6
def four (f : ℂ→ℂ→ℂ) := f 2 5-f 2 4-f 1 5+f 1 4
def atomJ (a b x y : ℂ) := ((-b*x-a*y)^3/6-(-a-b+a*x+b*y)^3/6)/(a+b)
def nodeJ (l r : Label) (i j : ℕ) (θ : ℝ) (a b : ℂ) :=
  (jBeam l r i j θ b a 0 - jBeam l r i j θ (-a) (-b) (-a-b))/(a+b)

theorem bracket_jets :
    bracket = (brList.map fun d => gammaJetWeight d • atomJet d).sum := by
  funext x y
  norm_num [brList, gammaJetWeight,undoFactor,atomJet,bracket,Nat.factorial]
  <;> ring

theorem bracket_nodes (x y : ℂ) : four (fun a b => atomJ a b x y)=bracket x y := by
  norm_num [four,atomJ,bracket]; ring

theorem bracket_limit (rh : RiemannHypothesis) (l r : Label) (hl : ValidLabel l) (hr : ValidLabel r)
    (i j : ℕ) {θ : ℝ} (hθ : 0<θ) (ht : θ≤1) :
    Tendsto (fun T => atoms l r i j θ T bracket) atTop (𝓝 (gammaUnit l r i j θ (1/200))) := by
  let jet (d : BrMon) := cc (1/200) d.m (fun a => cc (1/200) d.n (fun b => crossLimitC l r i j θ 0 (a+b) 0 0 a))
  have hjet (d : BrMon) : Tendsto (fun T => atomMap l r i j θ T (atomJet d)) atTop (𝓝 (jet d)) := by
    have H := marked_gamma_moment_tendsto rh l r hl hr i j d.m d.n hθ ht (by norm_num : (0:ℝ)<1/200)
      (by linarith : (2*(1/200:ℝ))*θ≤1/100)
    apply H.congr'
    apply Eventually.of_forall
    intro T
    change gammaCoeff l r i j d.m d.n θ T = atoms l r i j θ T (atomJet d)
    simp only [atoms,gammaCoeff,atomJet,mul_assoc]
  have hel (u : List BrMon) : Tendsto
      (fun T => atomMap l r i j θ T ((u.map fun d => gammaJetWeight d • atomJet d).sum)) atTop
      (𝓝 ((u.map fun d => gammaJetWeight d * jet d).sum)) := by
    induction u with
    | nil => simpa using (tendsto_const_nhds (x:=(0:ℂ)) (f:=atTop (α:=ℝ)))
    | cons d ds ih =>
      simp only [List.map_cons,List.sum_cons,map_add,map_smul,smul_eq_mul]
      exact ((hjet d).const_mul _).add ih
  change Tendsto (fun T => atomMap l r i j θ T bracket) _ _
  rw [bracket_jets]
  exact hel _

theorem node_limit (rh : RiemannHypothesis) (l r : Label) (hl : ValidLabel l) (hr : ValidLabel r)
    (i j : ℕ) {θ : ℝ} (hθ : 0<θ) (ht : θ≤1) (a b : ℂ)
    (ha : ‖a‖≤10) (hb : ‖b‖≤10) (hab : ‖a+b‖≤10) :
    Tendsto (fun T => atoms l r i j θ T (atomJ a b)) atTop (𝓝 (nodeJ l r i j θ a b)) := by
  have F := j_beam_limit rh l r hl hr i j hθ ht b a 0 hb (by rwa [add_comm])
  have G := j_beam_limit rh l r hl hr i j hθ ht (-a) (-b) (-a-b) (by simpa using ha)
    (by simpa only [←neg_add,norm_neg] using hab)
  unfold nodeJ
  rw [div_eq_mul_inv]
  apply (((F.sub G).mul_const (a+b)⁻¹)).congr'
  apply Eventually.of_forall
  intro T
  simp only [atoms,atomJ,←Finset.sum_sub_distrib,Finset.sum_mul,sub_mul,div_eq_mul_inv]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

#print axioms bracket_limit
end FortyBoxGram.Physical
end
