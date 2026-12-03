/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramRayTermSums
open MeasureTheory Set Complex BHB.MTP
open scoped BigOperators Nat Real
noncomputable section
namespace FortyBoxGram.Physical
open Native

/-- The rational native monomial obtained from one allocation of the
outer exponential, marked primes and left/right endpoint derivatives. -/
def nativeTerm {d : ℕ} (S T : Finset (Fin d)) (b : Fin d → ℕ) (k : ℚ) (P : Fin d → ℕ → ℚ)
    (L R : ℕ → ℚ) (t : Fin 4 → ℕ) (q : Fin d → ℕ) : FortyBoxGram.Term :=
  let p := fun i => b i+1+q i
  let left := fun i => p ((leftNumber S T i).1.1)
  let right := fun i => p ((rightNumber S i).1)
  let common := fun i => p ((commonNumber S T i).1.1)
  ⟨k^(t 0)/((t 0).factorial:ℚ)*(∏ i,P i (q i))*L (t 2)*R (t 3)*(∏ i,(p i).factorial:ℚ),
    0,1-(t 2:ℤ)-(axisDegree left:ℤ),1-(t 3:ℤ)-(axisDegree right:ℤ),-((axisDegree common+1:ℕ):ℤ)⟩

theorem split_axis_factorials {d : ℕ} (S T : Finset (Fin d)) (p : Fin d → ℕ) :
    (∏ i,((p i).factorial:ℝ)) =
      axisFac (fun i => p ((leftNumber S T i).1.1))*axisFac (fun i => p ((rightNumber S i).1))*
      axisFac (fun i => p ((commonNumber S T i).1.1)) := by
  obtain ⟨a,b,c⟩ := budgetPerm_sites S T
  rw [split_prod (budgetPerm S T)]
  simp only [a,b,c,axisFac]; ring

theorem native_cell {d : ℕ} (S T : Finset (Fin d)) (hcov : ∀ i,i∈S ∨ i∈T) (b : Fin d → ℕ)
    (k : ℚ) (P : Fin d → ℕ → ℚ) (L R : ℕ → ℚ) (t : Fin 4 → ℕ) (q : Fin d → ℕ)
    (i j : ℕ) {θ : ℚ} (hθ : 0<θ) :
    (termOf i j (θ:ℝ) (k:ℂ) (fun a n => (P a n:ℂ)) (fun n => (L n:ℂ)) (fun n => (R n:ℂ)) t q).cost θ S T b =
    (FortyBoxGram.evalTerm (i+1) (j+1) θ (nativeTerm S T b k P L R t q):ℂ) := by
  let p := fun a => b a+1+q a
  let l := fun a => p ((leftNumber S T a).1.1)
  let r := fun a => p ((rightNumber S a).1)
  let h := fun a => p ((commonNumber S T a).1.1)
  let s : ℤ := 1-(t 2:ℤ)-(axisDegree l:ℤ)
  let u : ℤ := 1-(t 3:ℤ)-(axisDegree r:ℤ)
  let B := FortyBoxGram.betaValue (i+1) (j+1) s u (axisDegree h+1) θ
  let M := k^(t 0)/((t 0).factorial:ℚ)*(∏ a,P a (q a))*L (t 2)*R (t 3)
  let F := ∏ a,((p a).factorial:ℚ)
  have es : ((i+1:ℕ):ℤ)-((axisDegree l:ℤ)+((i+t 2:ℕ):ℤ))=s := by dsimp [s]; omega
  have eu : ((j+1:ℕ):ℤ)-((axisDegree r:ℤ)+((j+t 3:ℕ):ℤ))=u := by dsimp [u]; omega
  have e := actual_beta hθ S T hcov p (i+1) (j+1) (i+t 2) (j+t 3)
  change endpointCoef (i+1) (i+t 2) θ*endpointCoef (j+1) (j+t 3) θ*budgetCell θ S T p (i+t 2) (j+t 3)=
    axisFac l*axisFac r*axisFac h*(FortyBoxGram.betaValue _ _ _ _ (axisDegree h+1) θ:ℝ) at e
  change _=axisFac l*axisFac r*axisFac h*(FortyBoxGram.betaValue (i+1) (j+1)
    (((i+1:ℕ):ℤ)-((axisDegree l:ℤ)+((i+t 2:ℕ):ℤ))) (((j+1:ℕ):ℤ)-((axisDegree r:ℤ)+((j+t 3:ℕ):ℤ))) (axisDegree h+1) θ:ℝ) at e
  rw [es,eu] at e
  have hf' : axisFac l*axisFac r*axisFac h=(∏ a,((p a).factorial:ℝ)) := (split_axis_factorials S T p).symm
  rw [hf'] at e
  have hF : (F:ℝ)=∏ a,((p a).factorial:ℝ) := by simp only [F,Rat.cast_prod,Rat.cast_natCast]
  change _=_*(B:ℝ) at e
  rw [←hF] at e
  have ce := congrArg ((↑) : ℝ → ℂ) e
  simp only [Complex.ofReal_mul,Complex.ofReal_ratCast] at ce
  have hc : FortyBoxGram.evalTerm (i+1) (j+1) θ (nativeTerm S T b k P L R t q)=M*F*B := by
    change (if -((axisDegree h+1:ℕ):ℤ)≤0 then _ else _)=_
    rw [if_pos (by omega)]
    simp only [nativeTerm,neg_neg,Int.toNat_natCast]
    rfl
  rw [hc]
  dsimp only [CellTerm.cost,termOf,coeffExp]
  change _=(((M*F*B:ℚ):ℂ))
  have hM : (M:ℂ)=(k:ℂ)^(t 0)/((t 0).factorial:ℂ)*(∏ a,(P a (q a):ℂ))*(L (t 2):ℂ)*(R (t 3):ℂ) := by
    simp only [M,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,Rat.cast_prod]
  rw [Rat.cast_mul,Rat.cast_mul,←hM]
  change (M:ℂ)*_*_*(budgetCell θ S T p (i+t 2) (j+t 3):ℝ)=_
  linear_combination (M:ℂ)*ce
end FortyBoxGram.Physical
end
