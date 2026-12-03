/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramFreePrimePeel

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
open Complex BHB.MTP
noncomputable section
namespace FortyBoxGram

def totRatio (n : ℕ) : ℂ := (n:ℂ)/((φ n:ℕ):ℂ)
def commonWeight (e α ν β : ℂ) (m : ℕ) : ℂ :=
  ((BHB.MT.SQ.cw m:ℝ):ℂ)*(∏ p ∈ m.primeFactors, tfac e α ν β p)
def primeWeight (z : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∏ p ∈ n.primeFactors, z p/((p:ℂ)-1)

theorem totRatio_mul {n m : ℕ} (h : Nat.Coprime n m) :
    totRatio (n*m)=totRatio n*totRatio m := by
  simp only [totRatio,Nat.totient_mul h,Nat.cast_mul,div_mul_div_comm]

theorem commonWeight_mul (e α ν β : ℂ) {n m : ℕ} (h : Nat.Coprime n m) :
    commonWeight e α ν β (n*m) = commonWeight e α ν β n*commonWeight e α ν β m := by
  simp only [commonWeight,BHB.MT.SQ.cw_mul_of_coprime h,Complex.ofReal_mul,
    h.primeFactors_mul,Finset.prod_union h.disjoint_primeFactors]
  ring

theorem commonWeight_sq (e α ν β : ℂ) {n : ℕ} (hs : Squarefree n) :
    commonWeight e α ν β n = primeWeight (tfac e α ν β) n := by
  simp only [commonWeight,BHB.MT.SQ.cw,BHB.MT.TA.moebius_sq_of_squarefree hs,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast,primeWeight,
    Finset.prod_div_distrib,←SN.totient_cast_of_squarefree hs]
  ring

theorem aWeight_as_qWeight (s : ℂ) {n : ℕ} (hs : Squarefree n) :
    aWeight s n = qWeight (fun p => (p:ℂ)^(-s)) n := by
  have hn : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr hs.ne_zero
  rw [aWeight,qWeight,←DG.cpow_eq_prod hs,
    show (-1-s:ℂ) = -1 + -s by ring,Complex.cpow_add _ _ hn,Complex.cpow_neg_one]
  ring

theorem freeWeight_sq (z : ℕ → ℂ) {n : ℕ} (hs : Squarefree n) :
    ((μ n:ℂ)*qWeight z n)*totRatio n = primeWeight (fun p => -z p) n := by
  have hn : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr hs.ne_zero
  have hmu : (μ n:ℂ) = ∏ p ∈ n.primeFactors, (-1:ℂ) := by
    rw [←ArithmeticFunction.isMultiplicative_moebius.prod_primeFactors hs]
    push_cast
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [ArithmeticFunction.moebius_apply_prime (Nat.prime_of_mem_primeFactors hp)]
    norm_num
  simp only [primeWeight,Finset.prod_div_distrib,←SN.totient_cast_of_squarefree hs]
  rw [qWeight,totRatio,hmu,
    show (∏ p ∈ n.primeFactors, - z p) =
      (∏ p ∈ n.primeFactors, (-1:ℂ))*(∏ p ∈ n.primeFactors, z p) by
        rw [←Finset.prod_mul_distrib]; simp]
  field_simp [hn]

/-- Exact local Euler coefficient of each pattern. D is the product of
all marks placed on the shared modulus, P,Q are the two free products.
The formula even permits P and Q to share accidental free primes: each
such prime has two denominators and is discarded by the collision bound.
It permits arbitrary exponents on the unmarked residual modulus m. -/
theorem incidence_weight (e α ν β : ℂ) (a q : ℕ → ℂ) (D m P Q : ℕ)
    (hd : Squarefree D) (hp : Squarefree P) (hq : Squarefree Q)
    (hdm : Nat.Coprime D m) (hP : Nat.Coprime (D*m) P) (hQ : Nat.Coprime (D*m) Q) :
    (μ (D*m):ℂ)^2*psiN e α ν β (D*m)*
      (((μ P:ℂ)*qWeight a P)*totRatio ((D*m)*P))*
      (((μ Q:ℂ)*qWeight q Q)*totRatio ((D*m)*Q)) =
    primeWeight (tfac e α ν β) D*primeWeight (fun p => -a p) P*
      primeWeight (fun p => -q p) Q*commonWeight e α ν β m := by
  have he (n : ℕ) : (μ n:ℂ)^2*psiN e α ν β n*(totRatio n)^2 =
      commonWeight e α ν β n := by
    simpa only [totRatio,commonWeight,BHB.MT.SQ.cw,Complex.ofReal_div,Complex.ofReal_natCast]
      using psiN_mul_sq e α ν β n
  rw [totRatio_mul hP,totRatio_mul hQ]
  calc _ = ((μ (D*m):ℂ)^2*psiN e α ν β (D*m)*(totRatio (D*m))^2)*
        (((μ P:ℂ)*qWeight a P)*totRatio P)*(((μ Q:ℂ)*qWeight q Q)*totRatio Q) := by ring
       _ = _ := by rw [he,freeWeight_sq a hp,freeWeight_sq q hq,commonWeight_mul _ _ _ _ hdm,
                          commonWeight_sq _ _ _ _ hd]; ring

end FortyBoxGram
end
