/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramCompactSeries
open scoped BigOperators Nat
noncomputable section
namespace FortyBoxGram.Series
open Physical Native FortyBoxMarked

def roleKey (role : PrimeRole) (w : ℕ) : Exponents :=
  let v := -((w+1:ℕ):ℤ)
  match role with
  | .shared | .bothFree => (0,0,v)
  | .freeLeft => (v,0,0)
  | .freeRight => (0,v,0)

def pulseSeries (P : PrimeRole → ℕ → ℚ) (role : PrimeRole) (r : ℕ) : Taylor :=
  PowerSeries.mk fun n => mono (roleKey role (r+n)) (P role n*((r+n).factorial:ℚ))

def unshared {d : ℕ} (A B : Finset (Fin d)) (i : Fin d) : PrimeRole :=
  if i∈A then if i∈B then .bothFree else .freeLeft else .freeRight

theorem placed_site {d : ℕ} (E A B : Finset (Fin d)) (r : Fin d → ℕ) (i : Fin d) (P : PrimeRole → ℕ → ℚ) :
    siteSeries (E∪A) (E∪B) r (fun a => P (slotRole E A B a)) i =
      if i∈E then pulseSeries P .shared (r i+1) else pulseSeries P (unshared A B i) (r i+1) := by
  by_cases he : i∈E <;> by_cases ha : i∈A <;> by_cases hb : i∈B <;>
    simp [siteSeries,siteKey,slotRole,pulseSeries,roleKey,unshared,he,ha,hb]

theorem sum_placements {d : ℕ} (A B : Finset (Fin d)) (r : Fin d → ℕ) (P : PrimeRole → ℕ → ℚ) :
    (∑ E : Finset (Fin d),∏ a,siteSeries (E∪A) (E∪B) r (fun i => P (slotRole E A B i)) a)=
      ∏ a,(pulseSeries P .shared (r a+1)+pulseSeries P (unshared A B a) (r a+1)) := by
  rw [Fintype.prod_add]
  apply Finset.sum_congr rfl; intro E _
  simp only [placed_site,Finset.prod_ite]
  have h : Finset.univ.filter (fun x : Fin d => x∉E)=Eᶜ := by ext i; simp
  rw [h]; simp

def core (k : ℚ) (L R : ℕ → ℚ) := PowerSeries.C diagonal*exponential k*leftJet L*rightJet R

def markedProduct (l r : Label) (P : PrimeRole → ℕ → ℚ) : Taylor :=
  ∑ t : LabelPattern l r,∏ a,(pulseSeries P .shared (labelDegree l r t a+1)+
    pulseSeries P (unshared (Pattern.leftSet t) (Pattern.rightSet t) a) (labelDegree l r t a+1))

theorem eval_factorized (l r : Label) (i j n : ℕ) (θ k : ℚ) (P : PrimeRole → ℕ → ℚ) (L R : ℕ → ℚ) :
    evalRays l r i j n θ k P L R = priced (i+1) (j+1) θ (PowerSeries.coeff n (core k L R*markedProduct l r P)) := by
  rw [evalRays_series]
  apply congrArg (priced _ _ _)
  apply congrArg (PowerSeries.coeff n)
  unfold markedProduct
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro t _
  let A := Pattern.leftSet t
  let B := Pattern.rightSet t
  let w := labelDegree l r t
  have eq (E : Finset (Fin (Pattern.Dim t))) : factorSeries (E∪A) (E∪B) w k (fun i => P (slotRole E A B i)) L R=
      core k L R*(∏ a,siteSeries (E∪A) (E∪B) w (fun i => P (slotRole E A B i)) a) := by
    dsimp only [factorSeries,core]; ring
  change (∑ E,factorSeries (E∪A) (E∪B) w k (fun i => P (slotRole E A B i)) L R)=_
  simp_rw [eq]; rw [←Finset.mul_sum,sum_placements]
end FortyBoxGram.Series
end
