/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import MarkedBoundedPhysical

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section

namespace FortyBoxGram

def divisorMark {ι : Type*} (J : Finset ι) (P : ι → ℕ) (u : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ J, if P i ∣ k then u i else 0

/-- A marked-prime constraint and the divisor from the GCD expansion
select exactly the multiples of their least common multiple. -/
theorem peel_divisor_marks {ι : Type*} (J : Finset ι) (P : ι → ℕ) (u : ι → ℝ)
    (hP : ∀ i ∈ J, 0 < P i) (N d : ℕ) (hd : 0 < d) (A : ℕ → ℝ) :
    ∑ k ∈ (Finset.Icc 1 N).filter (fun k => d ∣ k),
      ((μ k : ℝ)/k * A k) * divisorMark J P u k =
    ∑ i ∈ J, u i * (((μ (d.lcm (P i)) : ℝ)/(d.lcm (P i))) *
      BHB.M2.Tsum A N (d.lcm (P i))) := by
  classical
  unfold divisorMark
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hset : ((Finset.Icc 1 N).filter (fun k => d ∣ k)).filter (fun k => P i ∣ k) =
      (Finset.Icc 1 N).filter (fun k => d.lcm (P i) ∣ k) := by
    ext k
    simp only [Finset.mem_filter, Nat.lcm_dvd_iff, and_assoc]
  rw [← Finset.sum_filter, hset, ← Finset.sum_mul,
    BHB.M2.sum_multiples_moebius A N (Nat.lcm_pos hd (hP i hi)), mul_comm]

def taperArg (y : ℝ) (k : ℕ) : ℝ := Real.log (y/k) / Real.log y

theorem peel_to_LLsum {ι : Type*} (J : Finset ι) (P : ι → ℕ) (u : ι → ℝ)
    (hP : ∀ i ∈ J, 0 < P i) (y : ℝ) (hy : 0 ≤ y) (d : ℕ) (hd : 0 < d) (Q : ℝ → ℝ) :
    ∑ k ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun k => d ∣ k),
      ((μ k : ℝ)/k * Q (taperArg y k)) * divisorMark J P u k =
    ∑ i ∈ J, u i * (((μ (d.lcm (P i)) : ℝ)/(d.lcm (P i))) *
      BHB.MT.LLsum Q y (d.lcm (P i)) (d.lcm (P i)) 0) := by
  rw [peel_divisor_marks J P u hP ⌊y⌋₊ d hd (fun k => Q (taperArg y k))]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [taperArg]
  rw [BHB.M2.Tsum_eq_LLsum Q hy (Nat.lcm_pos hd (hP i hi))]

/-- Every summand, including a common prime, receives its own signed μ(D).
The RH uniform error applies with the same constant for every tuple and d. -/
theorem peel_asymp_of_RH (rh : RiemannHypothesis) :
    ∃ A : ℝ, ∀ {ι : Type} (J : Finset ι) (P : ι → ℕ) (u : ι → ℝ)
      (Q : ℝ → ℝ) (B y : ℝ) (d : ℕ), ContDiff ℝ 2 Q → Q 0 = 0 →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |Q x| + |deriv Q x| + |deriv (deriv Q) x| ≤ B) →
      2 ≤ y → 0 < d → (∀ i ∈ J, 0 < P i ∧ ((d.lcm (P i) : ℕ) : ℝ) ≤ y) →
      |(∑ k ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun k => d ∣ k),
          ((μ k : ℝ)/k * Q (taperArg y k)) * divisorMark J P u k) -
        (∑ i ∈ J, let D := d.lcm (P i)
          u i * (((μ D : ℝ) / D) * ((D : ℝ)/Nat.totient D *
            deriv Q (taperArg y D) / Real.log y)))| ≤
        ∑ i ∈ J, let D := d.lcm (P i)
          |u i| * |(μ D : ℝ)/D| * (A*B*BHB.mobiusF (1/32) D *
            (((D : ℝ)/y)^(1/32 : ℝ)/Real.log y + 1/Real.log y^2)) := by
  obtain ⟨C,hM⟩ := BHB.MT.mobiusHyp_of_RH rh
  obtain ⟨A,hA⟩ := BHB.MT.LLsum_asymp hM
  refine ⟨A, ?_⟩
  intro ι J P u Q B y d hQ h0 hB hy hd hP
  rw [peel_to_LLsum J P u (fun i hi => (hP i hi).1) y (by linarith) d hd Q,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  let D := d.lcm (P i)
  have hD : 1 ≤ D := Nat.lcm_pos hd (hP i hi).1
  have h := (hA Q B hQ h0 hB y hy D (by exact_mod_cast hD) (hP i hi).2 D hD).1
  change |u i * (((μ D : ℝ)/D) * BHB.MT.LLsum Q y D D 0) -
      u i * (((μ D : ℝ)/D) * ((D : ℝ)/Nat.totient D * deriv Q (taperArg y D) / Real.log y))| ≤ _
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left h (mul_nonneg (abs_nonneg _) (abs_nonneg _))

end FortyBoxGram
end
