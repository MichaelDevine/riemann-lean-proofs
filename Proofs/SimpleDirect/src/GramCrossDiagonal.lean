/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   SPDX-License-Identifier: Apache-2.0. The arithmetic diagonal proof
   specializes BHB.MTP.SS_diag in Kristian Muri Knausgård's public Lean source
   knausgard-rh-localised-simple-71338 (Apache-2.0) to
   independent left and right physical tapers. -/
import GramMellinTransport

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
open Complex BHB.MTP
noncomputable section
namespace FortyBoxGram.Native

def crossSS (g h : FortyBoxMellin.Family) (y : ℝ) (ε α ν β w : ℂ) : ℂ :=
  ∑ k₁ ∈ Finset.Icc 1 ⌊y⌋₊, ∑ k₂ ∈ Finset.Icc 1 ⌊y⌋₊,
    (((μ k₁ : ℝ) * g.taper y k₁ * ((μ k₂ : ℝ) * h.taper y k₂) : ℝ) : ℂ) *
      ((k₁ : ℂ) ^ (-1 - (ε + w)) * (k₂ : ℂ) ^ (ε + w) * Thq α ν β (k₂ / Nat.gcd k₁ k₂) (1 + ε))

theorem crossSS_diag (g h : FortyBoxMellin.Family) (y : ℝ) (ε α ν β w : ℂ) :
    crossSS g h y ε α ν β w
      = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((μ n : ℂ)) ^ 2 * psiN ε α ν β n * FortyBoxMellin.BHB.MTP.AAn g y (ε + w) n
          * FortyBoxMellin.BHB.MTP.QQn h y ε α ν β w n := by
  set N := ⌊y⌋₊ with hN
  set A : ℕ → ℕ → ℂ := fun n k =>
    if n ∣ k then (μ k : ℂ) * (g.taper y k : ℂ) * ((k / n : ℕ) : ℂ) ^ (-1 - (ε + w)) else 0 with hA
  set B : ℕ → ℕ → ℂ := fun n k =>
    if n ∣ k then (μ k : ℂ) * (h.taper y k : ℂ) * u2 ε α ν β w (k / n) else 0 with hB
  have hstep : ∀ k₁ ∈ Finset.Icc 1 N, ∀ k₂ ∈ Finset.Icc 1 N,
      (((μ k₁ : ℝ) * g.taper y k₁ * ((μ k₂ : ℝ) * h.taper y k₂) : ℝ) : ℂ) *
        ((k₁ : ℂ) ^ (-1 - (ε + w)) * (k₂ : ℂ) ^ (ε + w) * Thq α ν β (k₂ / Nat.gcd k₁ k₂) (1 + ε))
      = ∑ n ∈ Finset.Icc 1 N, psiN ε α ν β n * A n k₁ * B n k₂ := by
    intro k₁ h₁ k₂ _
    by_cases hs : Squarefree k₁ ∧ Squarefree k₂
    · rw [pair_identity hs.1 hs.2, Finset.mul_sum, DG.sum_divisors_gcd _ h₁]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases c1 : n ∣ k₁
      · by_cases c2 : n ∣ k₂
        · rw [if_pos ⟨c1, c2⟩, hA, hB]
          simp only [if_pos c1, if_pos c2]
          push_cast
          ring
        · rw [if_neg (fun h => c2 h.2), hB]
          simp only [if_neg c2]
          ring
      · rw [if_neg (fun h => c1 h.1), hA]
        simp only [if_neg c1]
        ring
    · have h0 : (μ k₁ : ℂ) = 0 ∨ (μ k₂ : ℂ) = 0 := by
        rcases not_and_or.mp hs with h | h
        · left
          rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
          simp
        · right
          rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
          simp
      have hl : (((μ k₁ : ℝ) * g.taper y k₁ * ((μ k₂ : ℝ) * h.taper y k₂) : ℝ) : ℂ)
          = (μ k₁ : ℂ) * (g.taper y k₁ : ℂ) * ((μ k₂ : ℂ) * (h.taper y k₂ : ℂ)) := by
        push_cast
        ring
      rw [hl]
      symm
      rcases h0 with hz | hz
      · rw [hz]
        simp only [zero_mul]
        refine Finset.sum_eq_zero fun n _ => ?_
        rw [hA]
        simp only [hz, zero_mul, ite_self, mul_zero]
      · rw [hz]
        simp only [zero_mul, mul_zero]
        refine Finset.sum_eq_zero fun n _ => ?_
        rw [hB]
        simp only [hz, zero_mul, ite_self, mul_zero]
  unfold crossSS
  rw [Finset.sum_congr rfl fun k₁ h₁ => Finset.sum_congr rfl fun k₂ h₂ => hstep k₁ h₁ k₂ h₂]
  rw [Finset.sum_congr rfl fun k₁ _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
  have e2 : ∑ k₁ ∈ Finset.Icc 1 N, ∑ k₂ ∈ Finset.Icc 1 N, psiN ε α ν β n * A n k₁ * B n k₂
      = psiN ε α ν β n * ((∑ k₁ ∈ Finset.Icc 1 N, A n k₁) * (∑ k₂ ∈ Finset.Icc 1 N, B n k₂)) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    ring
  have hg : (∑ k ∈ Finset.Icc 1 N, A n k) =
      (μ n:ℂ)*FortyBoxMellin.BHB.MTP.AAn g y (ε+w) n := by
    simpa only [hN,hA,FortyBoxMellin.BHB.MTP.Pm] using
      FortyBoxMellin.BHB.MTP.DG.sum_A g y (ε+w) hn0
  have hh : (∑ k ∈ Finset.Icc 1 N, B n k) =
      (μ n:ℂ)*FortyBoxMellin.BHB.MTP.QQn h y ε α ν β w n := by
    simpa only [hN,hB,FortyBoxMellin.BHB.MTP.Pm] using
      FortyBoxMellin.BHB.MTP.DG.sum_B h y ε α ν β w hn0
  rw [e2,hg,hh]
  ring

theorem crossSS_self (g : FortyBoxMellin.Family) (y : ℝ) (e α ν β w : ℂ) :
    crossSS g g y e α ν β w = FortyBoxMellin.BHB.MTP.SS g y e α ν β w := rfl

def midFamily (g h : FortyBoxMellin.Family) : FortyBoxMellin.Family where
  taper y k := (g.taper y k + h.taper y k)/2
  bounded := by
    intro y k hk
    rw [show (μ k:ℝ)*((g.taper y k + h.taper y k)/2) =
      (((μ k:ℝ)*g.taper y k) + ((μ k:ℝ)*h.taper y k))/2 by ring,abs_div]
    norm_num
    have ha := abs_add_le ((μ k:ℝ)*g.taper y k) ((μ k:ℝ)*h.taper y k)
    linarith [g.bounded y k hk,h.bounded y k hk]

theorem mid_four (g h : FortyBoxMellin.Family) (y : ℝ) (e α ν β w : ℂ) :
    4*FortyBoxMellin.BHB.MTP.SS (midFamily g h) y e α ν β w =
      crossSS g g y e α ν β w + crossSS g h y e α ν β w +
      crossSS h g y e α ν β w + crossSS h h y e α ν β w := by
  rw [←crossSS_self]
  unfold crossSS
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [midFamily]
  push_cast
  ring

end FortyBoxGram.Native
end
