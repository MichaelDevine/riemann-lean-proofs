/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramTupleEulerSum
import GramMarkedCoprimeAsymptotic

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
open BHB.MTP
noncomputable section
open Classical
namespace FortyBoxGram
open FortyBoxMarked Physical

theorem primebox_product_sq {N : ℕ} {I : Type*} [Fintype I] (x : I ↪ PrimeBox N) :
    Squarefree (∏ i, (x i).1) := by
  have hprime (i : I) : (x i).1.Prime := (Finset.mem_filter.mp (x i).2).2
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun i _ j _ hij => ?_)
    fun i _ => (hprime i).prime.squarefree
  simp only [Function.onFun,←Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (hprime i) (hprime j)).mpr (fun he => hij (x.injective (Subtype.ext he)))

theorem jointValue_congr (l r : Label) (N : ℕ) (L : ℝ) (F G : ℕ → ℕ → ℂ)
    (h : ∀ p q, Squarefree p → Squarefree q → F p q=G p q) :
    jointValue l r N L F = jointValue l r N L G := by
  unfold jointValue
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => ?_
  let w := (Pattern.split t x).1
  dsimp only
  rw [h (∏ i, (w.1 i).1) (∏ j, (w.2 j).1) (primebox_product_sq w.1) (primebox_product_sq w.2)]

theorem jointValue_sum (l r : Label) (N : ℕ) (L : ℝ)
    (S : Finset ℕ) (c : ℕ → ℂ) (F : ℕ → ℕ → ℕ → ℂ) :
    (∑ n ∈ S, c n*jointValue l r N L (F n)) =
      jointValue l r N L (fun p q => ∑ n ∈ S, c n*F n p q) := by
  simp only [jointValue,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun n _ => ?_
  ring

def leftLogProfile (i : ℕ) (y : ℝ) (s : ℂ) (v : ℝ) : ℂ :=
  (monoNorm i:ℂ)*Distinct67.WPC.BHB.MTP.AAm (Distinct67.WPC.monoTap i) (Real.log y) s v

def rightLogProfile (j : ℕ) (y : ℝ) (e α ν β w : ℂ) (v : ℝ) : ℂ :=
  (monoNorm j:ℂ)*Distinct67.WPC.BHB.MTP.QQm (Distinct67.WPC.monoTap j) (Real.log y) e α ν β w v

theorem baseA_log (i : ℕ) (y : ℝ) (s : ℂ) : baseA i y s =
    fun n => totRatio n*leftLogProfile i y s (Real.log (y/n)) := by
  funext n
  simp only [baseA,totRatio,leftLogProfile,Complex.ofReal_div,Complex.ofReal_natCast]
  ring

theorem baseQ_log (j : ℕ) (y : ℝ) (e α ν β w : ℂ) : baseQ j y e α ν β w =
    fun n => totRatio n*rightLogProfile j y e α ν β w (Real.log (y/n)) := by
  funext n
  simp only [baseQ,totRatio,rightLogProfile,Complex.ofReal_div,Complex.ofReal_natCast]
  ring

theorem peeled_aWeight (s : ℂ) (H : ℕ → ℂ) (N n P : ℕ) (hP : Squarefree P) :
    peeledValue N n (aWeight s) H P = peeledValue N n (qWeight (fun p => (p:ℂ)^(-s))) H P := by
  dsimp only [peeledValue]
  rw [aWeight_as_qWeight s (freshPart_squarefree hP n)]

end FortyBoxGram
end
