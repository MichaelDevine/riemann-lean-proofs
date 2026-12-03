/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import MarkedBoundedPhysical

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace FortyBoxGram

/-- The common form of the two coprime sums in the Ramanujan diagonal. -/
def coprimeSum (N n : ℕ) (C F : ℕ → ℂ) : ℂ :=
  ∑ a ∈ (Finset.Icc 1 N).filter (fun a => Nat.Coprime a n),
    (μ a : ℂ) * C a * F (n*a)

/-- Forcing any prescribed product P of free primes, for either coprime
sum, replaces the modulus n by nP and the length N by floor(N/P).
The Möbius sign and the entire complex multiplier C(P) survive. -/
theorem force_free (N n P : ℕ) (hnP : Nat.Coprime P n) (hP : 0 < P)
    (C F : ℕ → ℂ)
    (hC : ∀ i j : ℕ, 0 < i → 0 < j → Nat.Coprime i j → C (i*j) = C i * C j) :
    (∑ a ∈ Finset.Icc 1 N, if P ∣ a then
      (if Nat.Coprime a n then (μ a : ℂ) * C a * F (n*a) else 0) else 0) =
    ((μ P : ℂ) * C P) * coprimeSum (N/P) (n*P) C F := by
  classical
  rw [BHB.MTP.DG.sum_multiples _ _ hP, coprimeSum, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb0 : 0 < b := (Finset.mem_Icc.mp hb).1
  by_cases hpb : Nat.Coprime P b
  · have hbp := hpb.symm
    by_cases hbn : Nat.Coprime b n
    · rw [if_pos (Nat.coprime_mul_iff_left.mpr ⟨hnP,hbn⟩),
        if_pos (Nat.coprime_mul_iff_right.mpr ⟨hbn,hbp⟩),
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hpb, hC P b hP hb0 hpb,
        Nat.mul_assoc n P b]
      push_cast
      ring
    · have h₁ : ¬ Nat.Coprime (P*b) n := fun h => hbn (Nat.coprime_mul_iff_left.mp h).2
      have h₂ : ¬ Nat.Coprime b (n*P) := fun h => hbn (Nat.coprime_mul_iff_right.mp h).1
      simp [h₁,h₂]
  · have hμ : μ (P*b) = 0 :=
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree
        (fun h => hpb (Nat.coprime_of_squarefree_mul h))
    have h₂ : ¬ Nat.Coprime b (n*P) := fun h => hpb (Nat.coprime_mul_iff_right.mp h).2.symm
    simp [hμ,h₂]

def aWeight (lam : ℂ) (k : ℕ) : ℂ := (k : ℂ)^(-1-lam)
def qWeight (tau : ℕ → ℂ) (k : ℕ) : ℂ := (∏ p ∈ k.primeFactors, tau p)/(k:ℂ)

theorem aWeight_mul (lam : ℂ) (i j : ℕ) (_hi : 0 < i) (_hj : 0 < j) (_h : Nat.Coprime i j) :
    aWeight lam (i*j) = aWeight lam i * aWeight lam j := by
  simp only [aWeight, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]

theorem qWeight_mul (tau : ℕ → ℂ) (i j : ℕ) (_hi : 0 < i) (_hj : 0 < j) (h : Nat.Coprime i j) :
    qWeight tau (i*j) = qWeight tau i * qWeight tau j := by
  simp only [qWeight,h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors, Nat.cast_mul]
  rw [div_mul_div_comm]

end FortyBoxGram
end
