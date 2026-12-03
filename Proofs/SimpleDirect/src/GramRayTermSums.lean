/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramTaylorCells
open MeasureTheory Filter Set Complex BHB.MTP
open scoped BigOperators Nat Real
noncomputable section
namespace FortyBoxGram.Physical
open FortyBoxMarked Native

def iCoeffRow (a b c : ℂ) (role : PrimeRole) (n : ℕ) := coeffI a b c n role
def jCoeffRow (a b : ℂ) (role : PrimeRole) (n : ℕ) := coeffJ a b n role

def termCosts (l r : Label) (i j n : ℕ) (θ : ℝ) (k : ℂ)
    (P : PrimeRole → ℕ → ℂ) (L R : ℕ → ℂ) : ℂ :=
  ∑ t : LabelPattern l r,∑ E : Finset (Fin (Pattern.Dim t)),
    ((cellTerms i j n θ k (fun a => P (slotRole E (Pattern.leftSet t) (Pattern.rightSet t) a)) L R).map
      fun item => item.cost θ (E∪Pattern.leftSet t) (E∪Pattern.rightSet t) (labelDegree l r t)).sum

theorem mask_costs (l r : Label) (i j n : ℕ) (θ : ℝ) (k : ℂ) {τ : ℝ} (hτ : 0<τ)
    (A Q : ℂ → ℝ → ℂ) (K : ℂ → PrimeRole → ℝ → ℂ)
    (P : PrimeRole → ℕ → ℂ) (L R : ℕ → ℂ)
    (ha : ∀ x,ContDiff ℂ ⊤ (fun z => A z x)) (hq : ∀ x,ContDiff ℂ ⊤ (fun z => Q z x))
    (hk : ∀ i x,ContDiff ℂ ⊤ (fun z => K z i x))
    (eA : ∀ m x, cc τ m (fun z => A z x)=L m*(endpointCoef (i+1) (i+m) θ:ℂ)*(x:ℂ)^(i+m))
    (eQ : ∀ m x, cc τ m (fun z => Q z x)=R m*(endpointCoef (j+1) (j+m) θ:ℂ)*(x:ℂ)^(j+m))
    (eK : ∀ r m x, cc τ m (fun z => K z r x)=P r m*(x:ℂ)^m) :
    maskCoefficient l r θ A Q K τ n k = termCosts l r i j n θ k P L R := by
  unfold maskCoefficient termCosts
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun E _ => ?_
  let D := Pattern.Dim t
  let S := E∪Pattern.leftSet t
  let T := E∪Pattern.rightSet t
  let g := labelDegree l r t
  let role := slotRole E (Pattern.leftSet t) (Pattern.rightSet t)
  let items := cellTerms i j n θ k (fun a => P (role a)) L R
  let H := fun (x : Fin D → ℝ) (v : ℝ) => cc τ n (fun z => exp (k*z)*(∏ a,K z (role a) (x a))*
      A z (remLog θ S x-v)*Q z (remLog θ T x-v))
  have he (x : Fin D → ℝ) (v : ℝ) : H x v=(items.map fun term => term.point x (remLog θ S x-v) (remLog θ T x-v)).sum :=
    taylor_cell hτ n i j θ k x _ _ _ _ _ _ L R (ha _) (hq _) (fun a => hk (role a) _) (fun m => eA m _)
      (fun m => eQ m _) (fun a m => eK (role a) m _)
  change budgetField θ S T g H=(items.map fun term => term.cost θ S T g).sum
  have eq := funext fun x => funext (he x)
  rw [eq,terms_cost]

theorem i_explicit_costs (l r : Label) (i j n : ℕ) (θ : ℝ) (a b c k : ℂ) {τ : ℝ} (hτ : 0<τ) :
    cc τ n (fun z => exp (k*z)*Ishape l r i j θ (a*z) (b*z) (c*z)) =
      termCosts l r i j n θ k (iCoeffRow a b c) (coeffL b) (coeffR a c) := by
  rw [i_ray_coeff l r i j θ a b c k hτ n]
  apply mask_costs l r i j n θ k hτ
  · intro x; unfold leftI; fun_prop
  · intro x; unfold rightI; fun_prop
  · intro role x; cases role <;> unfold iPulse localLimit <;> fun_prop
  · exact fun m x => endJet_left hτ m i θ x b
  · exact fun m x => endJet_right hτ m j θ x a c
  · exact fun role m x => expPulse_i hτ m a b c role x

theorem j_explicit_costs (l r : Label) (i j n : ℕ) (θ : ℝ) (a b k : ℂ) {τ : ℝ} (hτ : 0<τ) :
    cc τ n (fun z => exp (k*z)*Jshape l r i j θ (a*z) (b*z)) =
      termCosts l r i j n θ k (jCoeffRow a b) (coeffL a) (coeffL b) := by
  rw [j_ray_coeff l r i j θ a b k hτ n]
  apply mask_costs l r i j n θ k hτ
  · intro x; unfold leftI; fun_prop
  · intro x; unfold leftI; fun_prop
  · intro role x; cases role <;> unfold jPulse localLimit <;> fun_prop
  · exact fun m x => endJet_left hτ m i θ x a
  · exact fun m x => endJet_left hτ m j θ x b
  · exact fun role m x => expPulse_j hτ m a b role x
end FortyBoxGram.Physical
end
