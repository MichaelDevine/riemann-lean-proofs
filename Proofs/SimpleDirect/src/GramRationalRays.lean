/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramNativeCellEval
open MeasureTheory Set Complex BHB.MTP
open scoped BigOperators Nat Real
noncomputable section
namespace FortyBoxGram.Physical
open FortyBoxMarked Native

def qExp (a : ℚ) (n : ℕ) : ℚ := a^n/(n ! :ℚ)
def qI (a b c : ℚ) (role : PrimeRole) (n : ℕ) : ℚ :=
  match role with
  | .shared => if n=0 then 1 else 0
  | .bothFree => 0
  | .freeLeft => -qExp (-b) n
  | .freeRight => (if n=0 then 1 else 0)-qExp (-a) n-qExp (-c) n
def qJ (a b : ℚ) (role : PrimeRole) (n : ℕ) : ℚ :=
  match role with
  | .shared => if n=0 then 1 else 0
  | .bothFree => 0
  | .freeLeft => -qExp (-a) n
  | .freeRight => -qExp (-b) n
def qL (a : ℚ) : ℕ → ℚ | 0 => 1 | 1 => a | _+2 => 0
def qR (a c : ℚ) : ℕ → ℚ | 0 => 1 | 1 => a+c | 2 => a*c | _+3 => 0

def cellRats {d : ℕ} (S T : Finset (Fin d)) (b : Fin d → ℕ) (k : ℚ) (P : Fin d → ℕ → ℚ) (L R : ℕ → ℚ) (n : ℕ) :=
  (assignments 4 n).flatMap fun t => (assignments d (t 1)).map (nativeTerm S T b k P L R t)

def evalRays (l r : Label) (i j n : ℕ) (θ k : ℚ) (P : PrimeRole → ℕ → ℚ) (L R : ℕ → ℚ) : ℚ :=
  ∑ t : LabelPattern l r,∑ E : Finset (Fin (Pattern.Dim t)),
    ((cellRats (E∪Pattern.leftSet t) (E∪Pattern.rightSet t) (labelDegree l r t) k
      (fun a => P (slotRole E (Pattern.leftSet t) (Pattern.rightSet t) a)) L R n).map
      (FortyBoxGram.evalTerm (i+1) (j+1) θ)).sum

private theorem map_costs {d : ℕ} (S T : Finset (Fin d)) (hcov : ∀ i,i∈S ∨ i∈T) (b : Fin d → ℕ)
    (k : ℚ) (P : Fin d → ℕ → ℚ) (L R : ℕ → ℚ) (n i j : ℕ) {θ : ℚ} (hθ : 0<θ) :
    ((cellTerms i j n θ k (fun a m => (P a m:ℂ)) (fun m => (L m:ℂ)) (fun m => (R m:ℂ))).map
      (fun a => a.cost θ S T b)).sum =
    (((cellRats S T b k P L R n).map (FortyBoxGram.evalTerm (i+1) (j+1) θ)).sum:ℂ) := by
  push_cast
  simp only [cellTerms,cellRats,List.map_flatMap,List.map_map,sum_frags]
  apply congrArg List.sum
  apply List.map_congr_left; intro t _
  apply congrArg List.sum
  apply List.map_congr_left; intro q _
  exact native_cell S T hcov b k P L R t q i j hθ

theorem rational_costs (l r : Label) (i j n : ℕ) (k : ℚ) (P : PrimeRole → ℕ → ℚ) (L R : ℕ → ℚ)
    {θ : ℚ} (hθ : 0<θ) :
    termCosts l r i j n θ k (fun a m => (P a m:ℂ)) (fun m => (L m:ℂ)) (fun m => (R m:ℂ)) =
    (evalRays l r i j n θ k P L R : ℂ) := by
  simp only [termCosts,evalRays,Rat.cast_sum]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun E _ => ?_
  apply map_costs
  · intro i
    rcases Finset.mem_union.mp ((Pattern.slots_cover t) ▸ Finset.mem_univ i) with hs|ht
    · exact Or.inl (Finset.mem_union_right _ hs)
    · exact Or.inr (Finset.mem_union_right _ ht)
  · exact hθ

private theorem castL (a : ℚ) (n : ℕ) : (qL a n:ℂ)=coeffL a n := by
  cases n with
  | zero => simp [qL,coeffL]
  | succ n => cases n <;> simp [qL,coeffL]
private theorem castR (a b : ℚ) (n : ℕ) : (qR a b n:ℂ)=coeffR a b n := by
  cases n with
  | zero => simp [qR,coeffR]
  | succ n => cases n with
    | zero => simp [qR,coeffR]
    | succ n => cases n <;> simp [qR,coeffR]

theorem i_ray_rational (l r : Label) (i j n : ℕ) {θ : ℚ} (hθ : 0<θ) (a b c k : ℚ) {τ : ℝ} (hτ : 0<τ) :
    cc τ n (fun z => exp ((k:ℂ)*z)*Ishape l r i j θ ((a:ℂ)*z) ((b:ℂ)*z) ((c:ℂ)*z)) =
      (evalRays l r i j n θ k (qI a b c) (qL b) (qR a c):ℂ) := by
  rw [i_explicit_costs _ _ _ _ _ _ _ _ _ _ hτ,←rational_costs _ _ _ _ _ _ _ _ _ hθ]
  have hP (role : PrimeRole) (m : ℕ) : (qI a b c role m:ℂ)=iCoeffRow a b c role m := by
    cases role <;> by_cases h : m=0 <;> simp [qI,qExp,iCoeffRow,coeffI,coeffExp,h]
  simp only [hP,castL,castR]

theorem j_ray_rational (l r : Label) (i j n : ℕ) {θ : ℚ} (hθ : 0<θ) (a b k : ℚ) {τ : ℝ} (hτ : 0<τ) :
    cc τ n (fun z => exp ((k:ℂ)*z)*Jshape l r i j θ ((a:ℂ)*z) ((b:ℂ)*z)) =
      (evalRays l r i j n θ k (qJ a b) (qL a) (qL b):ℂ) := by
  rw [j_explicit_costs _ _ _ _ _ _ _ _ _ hτ,←rational_costs _ _ _ _ _ _ _ _ _ hθ]
  have hP (role : PrimeRole) (m : ℕ) : (qJ a b role m:ℂ)=jCoeffRow a b role m := by
    cases role <;> by_cases h : m=0 <;> simp [qJ,qExp,jCoeffRow,coeffJ,coeffExp,h]
  simp only [hP,castL]
end FortyBoxGram.Physical
end
