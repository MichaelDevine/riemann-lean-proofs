/- Public analytic layer from Kristian Muri Knausgård's Lean development "A formal proof, assuming the
   Riemann hypothesis, that at least 85.669% of the zeros of the Riemann zeta function are distinct"
   (28 November 2026, Apache-2.0), split by source section into modules for separate compilation.
   NOTICE.md reproduces the original notice and credits and records the one modified line.
   Redistributed by Michael Devine, mike@circumjovial.com, https://circumjovial.com
   SPDX-License-Identifier: Apache-2.0 -/
import PublicLayer043
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section Src_Distinct67_WPD_Principal_Ident

open Filter Complex
open scoped BigOperators ArithmeticFunction Real

noncomputable section

namespace Distinct67.WPD
open LowBand BHB BHB.Red

namespace Ident

def bnd (β : Betas) (T : ℝ) (k n : ℕ) : ℝ :=
  (if k ∣ n ∧ Squarefree k then C0 β * Real.log T else 0) +
    (if Squarefree k ∧ (kred k n).Prime then C1 β * (Real.log (kred k n) / ((kred k n : ℝ) - 1)) else 0)

theorem term_le_bnd (β : Betas) {T : ℝ} (hT : 3 ≤ T) {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hnT : (n : ℝ) ≤ T) {b : ℝ} (hb : |b| ≤ 1) (hb0 : ¬ Squarefree k → b = 0) :
    |term β T b k n| ≤ bnd β T k n := by
  have hT0 : 0 < T := by linarith
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hC0 := C0_nonneg β
  have hC1 := C1_nonneg β
  have hf : ∀ ℓ : ℕ, ℓ.Prime → 0 ≤ C1 β * (Real.log ℓ / ((ℓ : ℝ) - 1)) := by
    intro ℓ hℓ
    have : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
    have : 0 ≤ Real.log ℓ := Real.log_nonneg (by linarith)
    exact mul_nonneg hC1 (div_nonneg this (by linarith))
  by_cases hsq : Squarefree k
  · by_cases h1 : kred k n = 1
    · have hkn : k ∣ n := (kred_eq_one_iff hk).mp h1
      have hnp : ¬ (kred k n).Prime := by rw [h1]; exact Nat.not_prime_one
      unfold bnd
      rw [if_pos ⟨hkn, hsq⟩, if_neg (fun h => hnp h.2), add_zero]
      exact term_one β hT hk hn hnT hkn hb
    · have hkn : ¬ k ∣ n := fun h => h1 ((kred_eq_one_iff hk).mpr h)
      by_cases hp : (kred k n).Prime
      · unfold bnd
        rw [if_neg (fun h => hkn h.1), if_pos ⟨hsq, hp⟩, zero_add]
        exact term_prime β hT0 hk hn hp hb
      · have h0 : term β T b k n = 0 := by
          by_cases h2 : (kred k n).primeFactors.card = 2
          · exact term_two β T hk hsq h1 hp h2 b
          · exact term_three β T hk hsq h1 hp h2 b
        rw [h0, abs_zero]
        unfold bnd
        rw [if_neg (fun h => hkn h.1), if_neg (fun h => hp h.2), add_zero]
  · have : b = 0 := hb0 hsq
    subst this
    have h0 : term β T 0 k n = 0 := by unfold term; simp
    rw [h0, abs_zero]
    unfold bnd
    rw [if_neg (fun h => hsq h.2), if_neg (fun h => hsq h.1), add_zero]

theorem combo_eq (L : LowBand.Data) (β : Betas) {T : ℝ} (hT : 1 ≤ T) {n : ℕ} (hn : 1 ≤ n) (hnT : (n : ℝ) ≤ T) :
    Phi L β T n - (Real.log T - Real.log (2 * π)) * diagCoef L T n + forwCoef L T n
      - ∑ k ∈ Krange L.θ T, L.b T k * ckn T k n = ∑ k ∈ Krange L.θ T, term β T (L.b T k) k n := by
  rw [diagCoef_eq L hT hn hnT, forwCoef_eq L hT hn hnT]
  unfold Phi term
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

theorem sum_div_part (β : Betas) (T : ℝ) {θ : ℝ} {n R : ℕ} (hn : n ≠ 0) (hR : n.primeFactors.card ≤ R)
    (hL : 0 ≤ Real.log T) :
    ∑ k ∈ Krange θ T, (if k ∣ n ∧ Squarefree k then C0 β * Real.log T else 0) ≤
      2 ^ R * (C0 β * Real.log T) := by
  rw [← Finset.sum_filter]
  have hsub : (Krange θ T).filter (fun k => k ∣ n ∧ Squarefree k) ⊆ n.divisors.filter Squarefree := by
    intro k hk
    have h := (Finset.mem_filter.mp hk).2
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h.1, hn⟩, h.2⟩
  have hc := (Finset.card_le_card hsub).trans (card_sqfree_divisors_le hn)
  have hc' : (((Krange θ T).filter (fun k => k ∣ n ∧ Squarefree k)).card : ℝ) ≤ 2 ^ R := by
    have : 2 ^ n.primeFactors.card ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) hR
    exact_mod_cast hc.trans this
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc' (mul_nonneg (C0_nonneg β) hL)

theorem sum_prime_part (β : Betas) {T : ℝ} (hT : 1 ≤ T) {θ : ℝ} (hθ : θ ≤ 1) {n R : ℕ} (hn : n ≠ 0)
    (hR : n.primeFactors.card ≤ R) :
    ∑ k ∈ Krange θ T, (if Squarefree k ∧ (kred k n).Prime then
        C1 β * (Real.log (kred k n) / ((kred k n : ℝ) - 1)) else 0) ≤
      2 ^ R * (C1 β * (2 * (Real.log T + (Real.log 4 + 4)))) := by
  rw [← Finset.sum_filter]
  set A := (Krange θ T).filter (fun k => Squarefree k ∧ (kred k n).Prime)
  set N := ⌊T⌋₊
  set PR := (Finset.Icc 1 N).filter Nat.Prime
  set SD := n.divisors.filter Squarefree
  set f : ℕ → ℝ := fun ℓ => C1 β * (Real.log ℓ / ((ℓ : ℝ) - 1))
  have hf0 : ∀ ℓ ∈ PR, 0 ≤ f ℓ := by
    intro ℓ hℓ
    have hp := (Finset.mem_filter.mp hℓ).2
    have : (2 : ℝ) ≤ ℓ := by exact_mod_cast hp.two_le
    have : 0 ≤ Real.log ℓ := Real.log_nonneg (by linarith)
    exact mul_nonneg (C1_nonneg β) (div_nonneg this (by linarith))
  set φ : ℕ → ℕ × ℕ := fun k => (Nat.gcd k n, kred k n)
  have hinj : Set.InjOn φ A := by
    intro k₁ _ k₂ _ he
    have h1 := gcd_mul_kred k₁ n
    have h2 := gcd_mul_kred k₂ n
    simp only [φ, Prod.mk.injEq] at he
    rw [← h1, ← h2, he.1, he.2]
  have himg : A.image φ ⊆ SD ×ˢ PR := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    have hkA := Finset.mem_filter.mp hk
    have hk1 := (BHB.Arith.Asm.mem_Krange hkA.1).1
    have hkT := (BHB.Arith.Asm.mem_Krange hkA.1).2
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k n, hn⟩,
        hkA.2.1.squarefree_of_dvd (Nat.gcd_dvd_left k n)⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(LowBand.SumKAux.kred_bounds hk1).1, ?_⟩, hkA.2.2⟩
      have hle := (LowBand.SumKAux.kred_bounds (p := n) hk1).2
      have hkT' : (k : ℝ) ≤ T := hkT.trans
        ((Real.rpow_le_rpow_of_exponent_le hT hθ).trans_eq (Real.rpow_one T))
      exact Nat.le_floor ((Nat.cast_le.mpr hle).trans hkT')
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hT)
  have hlogN : Real.log N ≤ Real.log T :=
    Real.log_le_log (by exact_mod_cast hN1) (Nat.floor_le (by linarith))
  calc ∑ k ∈ A, f (kred k n) = ∑ x ∈ A.image φ, f x.2 :=
        (Finset.sum_image (f := fun x : ℕ × ℕ => f x.2) hinj).symm
    _ ≤ ∑ x ∈ SD ×ˢ PR, f x.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg himg fun x hx _ => hf0 x.2 (Finset.mem_product.mp hx).2
    _ = (SD.card : ℝ) * ∑ ℓ ∈ PR, f ℓ := by
        rw [Finset.sum_product]
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ R * (C1 β * (2 * (Real.log T + (Real.log 4 + 4)))) := by
        have hc : (SD.card : ℝ) ≤ 2 ^ R := by
          have : 2 ^ n.primeFactors.card ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) hR
          exact_mod_cast (card_sqfree_divisors_le hn).trans this
        have hs : ∑ ℓ ∈ PR, f ℓ ≤ C1 β * (2 * (Real.log T + (Real.log 4 + 4))) := by
          simp only [f]
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ((sum_primes_log_le N hN1).trans ?_) (C1_nonneg β)
          linarith
        have hs0 : 0 ≤ ∑ ℓ ∈ PR, f ℓ := Finset.sum_nonneg hf0
        calc (SD.card : ℝ) * ∑ ℓ ∈ PR, f ℓ ≤ 2 ^ R * ∑ ℓ ∈ PR, f ℓ :=
              mul_le_mul_of_nonneg_right hc hs0
          _ ≤ 2 ^ R * (C1 β * (2 * (Real.log T + (Real.log 4 + 4)))) :=
              mul_le_mul_of_nonneg_left hs (by positivity)

theorem per_n (L : LowBand.Data) (hPb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |L.P x| ≤ 1) (β : Betas) (R : ℕ) :
    ∃ C : ℝ, ∀ T : ℝ, 3 ≤ T → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ T → n.primeFactors.card ≤ R →
      |Phi L β T n - (Real.log T - Real.log (2 * π)) * diagCoef L T n + forwCoef L T n
        - ∑ k ∈ Krange L.θ T, L.b T k * ckn T k n| ≤ C * Real.log T ∧
      |diagCoef L T n| ≤ 2 ^ R * Real.log T := by
  refine ⟨2 ^ R * (C0 β + C1 β * (2 * (1 + (Real.log 4 + 4)))), fun T hT n hn hnT hR => ⟨?_, ?_⟩⟩
  · have hT1 : (1 : ℝ) ≤ T := by linarith
    have hL1 : 1 ≤ Real.log T := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have hn0 : n ≠ 0 := by omega
    rw [combo_eq L β hT1 hn hnT]
    have hθ1 : L.θ ≤ 1 := by linarith [L.hθ']
    calc |∑ k ∈ Krange L.θ T, term β T (L.b T k) k n|
        ≤ ∑ k ∈ Krange L.θ T, |term β T (L.b T k) k n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Krange L.θ T, bnd β T k n := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 := (BHB.Arith.Asm.mem_Krange hk).1
          exact term_le_bnd β hT hk1 (by omega) hnT (LowBand.abs_b_le L hPb (by linarith) hk)
            (fun h => LowBand.b_eq_zero_of_not_squarefree L h)
      _ = ∑ k ∈ Krange L.θ T, (if k ∣ n ∧ Squarefree k then C0 β * Real.log T else 0) +
          ∑ k ∈ Krange L.θ T, (if Squarefree k ∧ (kred k n).Prime then
            C1 β * (Real.log (kred k n) / ((kred k n : ℝ) - 1)) else 0) := by
          unfold bnd; rw [Finset.sum_add_distrib]
      _ ≤ 2 ^ R * (C0 β * Real.log T) + 2 ^ R * (C1 β * (2 * (Real.log T + (Real.log 4 + 4)))) :=
          add_le_add (sum_div_part β T hn0 hR (by linarith)) (sum_prime_part β hT1 hθ1 hn0 hR)
      _ ≤ 2 ^ R * (C0 β + C1 β * (2 * (1 + (Real.log 4 + 4)))) * Real.log T := by
          have hC1 := C1_nonneg β
          have h4 : 0 ≤ Real.log 4 + 4 := by have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4); linarith
          have : C1 β * (2 * (Real.log T + (Real.log 4 + 4))) ≤
              C1 β * (2 * (1 + (Real.log 4 + 4))) * Real.log T := by
            have : 2 * (Real.log T + (Real.log 4 + 4)) ≤ 2 * (1 + (Real.log 4 + 4)) * Real.log T := by
              nlinarith
            calc C1 β * (2 * (Real.log T + (Real.log 4 + 4))) ≤ C1 β * (2 * (1 + (Real.log 4 + 4)) * Real.log T) :=
                  mul_le_mul_of_nonneg_left this hC1
              _ = _ := by ring
          have hp : (0 : ℝ) ≤ 2 ^ R := by positivity
          nlinarith
  · have hT1 : (1 : ℝ) ≤ T := by linarith
    have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1
    have hn0 : n ≠ 0 := by omega
    rw [diagCoef_eq L hT1 hn hnT]
    calc |∑ k ∈ Krange L.θ T, (if k ∣ n then L.b T k * Real.log (n / k : ℕ) else 0)|
        ≤ ∑ k ∈ Krange L.θ T, |(if k ∣ n then L.b T k * Real.log (n / k : ℕ) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Krange L.θ T, (if k ∣ n ∧ Squarefree k then 1 * Real.log T else 0) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 := (BHB.Arith.Asm.mem_Krange hk).1
          by_cases h1 : k ∣ n
          · by_cases hsq : Squarefree k
            · rw [if_pos h1, if_pos ⟨h1, hsq⟩, abs_mul]
              have hb := LowBand.abs_b_le L hPb (by linarith) hk
              have hl0 : 0 ≤ Real.log (n / k : ℕ) := Real.log_natCast_nonneg _
              have hl : Real.log (n / k : ℕ) ≤ Real.log T := by
                rcases Nat.eq_zero_or_pos (n / k) with h0 | h0
                · rw [h0, Nat.cast_zero, Real.log_zero]; exact hL0
                · exact Real.log_le_log (by exact_mod_cast h0)
                    ((Nat.cast_le.mpr (Nat.div_le_self n k)).trans hnT)
              rw [abs_of_nonneg hl0]
              exact mul_le_mul hb hl hl0 zero_le_one
            · rw [if_pos h1, if_neg (fun h => hsq h.2), LowBand.b_eq_zero_of_not_squarefree L hsq]
              simp
          · rw [if_neg h1, if_neg (fun h => h1 h.1)]
            simp
      _ ≤ 2 ^ R * (1 * Real.log T) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hsub : (Krange L.θ T).filter (fun k => k ∣ n ∧ Squarefree k) ⊆ n.divisors.filter Squarefree := by
            intro k hk
            have h := (Finset.mem_filter.mp hk).2
            exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h.1, hn0⟩, h.2⟩
          have hc := (Finset.card_le_card hsub).trans (card_sqfree_divisors_le hn0)
          have hc' : (((Krange L.θ T).filter (fun k => k ∣ n ∧ Squarefree k)).card : ℝ) ≤ 2 ^ R := by
            have : 2 ^ n.primeFactors.card ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) hR
            exact_mod_cast hc.trans this
          exact mul_le_mul_of_nonneg_right hc' (by linarith)
      _ = 2 ^ R * Real.log T := by ring

end Ident

end Distinct67.WPD
end
end Src_Distinct67_WPD_Principal_Ident

section Src_Distinct67_WPD_Principal_Main

open Filter Complex
open scoped BigOperators ArithmeticFunction Real

noncomputable section

namespace Distinct67.WPD
open LowBand BHB BHB.Red

namespace NData
variable (D : NData)

example (w : BHB.Weight) (β : Betas) (hβ : SmoothSums w β) :
    ∃ C η T₀ : ℝ, 0 < η ∧ ∀ T ≥ T₀,
      ‖D.MainV w T - ((w.kap1 * (T / (2 * π)) * D.PhiSum β T : ℝ) : ℂ)‖ ≤ C * T ^ (1 - η) :=
  D.MainV_approx_Phi w β hβ

theorem main_ident (w : BHB.Weight) (β : Betas) (R : ℕ)
    (hR : ∀ᶠ T : ℝ in atTop, ∀ n ∈ D.S T, n.primeFactors.card ≤ R) :
    ∃ C : ℝ, ∀ᶠ T : ℝ in atTop,
      ‖((w.kap1 * (T / (2 * π)) * D.PhiSum β T : ℝ) : ℂ) - D.Gdiag w T + D.Forw w T
        - ((w.kap1 * (T / (2 * π)) *
            ∑ n ∈ D.S T, D.v T n / n * ∑ k ∈ Krange D.L.θ T, D.L.b T k * ckn T k n : ℝ) : ℂ)‖
        ≤ C * T * Real.log T := by
  obtain ⟨Cn, hCn⟩ := Ident.per_n D.L D.hPb β R
  obtain ⟨CG, TG, hG⟩ := LowBand.Gam_one w
  obtain ⟨Cs, Ts, hs⟩ := D.hsum
  set κ := w.kap1 with hκ
  refine ⟨|κ| / (2 * π) * |Cn| * |Cs| + |CG| * 2 ^ R * |Cs|, ?_⟩
  filter_upwards [hR, eventually_ge_atTop (max (max TG Ts) 3)] with T hRT hT
  have hTG : T ≥ TG := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hTs : T ≥ Ts := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hπ : 0 < 2 * π := by positivity
  set L := Real.log T
  set c₀ := Real.log (2 * π)

  have hnT : ∀ n ∈ D.S T, 1 ≤ n ∧ (n : ℝ) ≤ T := by
    intro n hn
    have h := D.hS T (by linarith) hn
    refine ⟨BHB.Red.one_le_of_mem_Krange h, (BHB.Red.le_of_mem_Krange hT0.le h).trans ?_⟩
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) D.hh₁.le).trans_eq (Real.rpow_one T)
  set E : ℕ → ℝ := fun n => Phi D.L β T n - (L - c₀) * diagCoef D.L T n + forwCoef D.L T n
    - ∑ k ∈ Krange D.L.θ T, D.L.b T k * ckn T k n with hE
  set PS := ∑ n ∈ D.S T, D.v T n / n * Phi D.L β T n
  set DS := ∑ n ∈ D.S T, D.v T n / n * diagCoef D.L T n
  set FS := ∑ n ∈ D.S T, D.v T n / n * forwCoef D.L T n
  set MS := ∑ n ∈ D.S T, D.v T n / n * ∑ k ∈ Krange D.L.θ T, D.L.b T k * ckn T k n
  have hES : ∑ n ∈ D.S T, D.v T n / n * E n = PS - (L - c₀) * DS + FS - MS := by
    simp only [PS, DS, FS, MS]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hE]
    ring
  have hk0 : w.k 0 = ((κ / (2 * π) : ℝ) : ℂ) := TMA.T12.k_zero w.toHeightWeight
  have hlog : Real.log (T / (2 * π)) = L - c₀ := Real.log_div hT0.ne' hπ.ne'
  set G₀ : ℂ := ((κ * T * Real.log (T / (2 * π)) / (2 * π) : ℝ) : ℂ)
  have hid : ((κ * (T / (2 * π)) * D.PhiSum β T : ℝ) : ℂ) - D.Gdiag w T + D.Forw w T
      - ((κ * (T / (2 * π)) * MS : ℝ) : ℂ) =
      ((κ * (T / (2 * π)) * ∑ n ∈ D.S T, D.v T n / n * E n : ℝ) : ℂ) - (Gam w T 1 - G₀) * (DS : ℂ) := by
    rw [hES, show D.PhiSum β T = PS from rfl, show D.Gdiag w T = Gam w T 1 * (DS : ℂ) from rfl,
      show D.Forw w T = ((T : ℂ) * w.k 0) * (FS : ℂ) from rfl, hk0]
    simp only [G₀, hlog]
    push_cast
    ring
  rw [hid]

  have hsum0 : 0 ≤ ∑ n ∈ D.S T, |D.v T n| / n := Finset.sum_nonneg fun n _ => by positivity
  have hsumC : ∑ n ∈ D.S T, |D.v T n| / n ≤ |Cs| := (hs T hTs).trans (le_abs_self _)
  have b1 : |∑ n ∈ D.S T, D.v T n / n * E n| ≤ |Cn| * L * |Cs| := by
    calc |∑ n ∈ D.S T, D.v T n / n * E n| ≤ ∑ n ∈ D.S T, |D.v T n / n * E n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ D.S T, |D.v T n| / n * (|Cn| * L) := by
          refine Finset.sum_le_sum fun n hn => ?_
          obtain ⟨h1, h2⟩ := hnT n hn
          rw [abs_mul, abs_div, Nat.abs_cast]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (hCn T hT3 n h1 h2 (hRT n hn)).1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hL0)
      _ = (∑ n ∈ D.S T, |D.v T n| / n) * (|Cn| * L) := by rw [Finset.sum_mul]
      _ ≤ |Cs| * (|Cn| * L) := mul_le_mul_of_nonneg_right hsumC (by positivity)
      _ = |Cn| * L * |Cs| := by ring
  have b2 : |DS| ≤ 2 ^ R * L * |Cs| := by
    calc |DS| ≤ ∑ n ∈ D.S T, |D.v T n / n * diagCoef D.L T n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ D.S T, |D.v T n| / n * (2 ^ R * L) := by
          refine Finset.sum_le_sum fun n hn => ?_
          obtain ⟨h1, h2⟩ := hnT n hn
          rw [abs_mul, abs_div, Nat.abs_cast]
          exact mul_le_mul_of_nonneg_left (hCn T hT3 n h1 h2 (hRT n hn)).2 (by positivity)
      _ = (∑ n ∈ D.S T, |D.v T n| / n) * (2 ^ R * L) := by rw [Finset.sum_mul]
      _ ≤ |Cs| * (2 ^ R * L) := mul_le_mul_of_nonneg_right hsumC (by positivity)
      _ = 2 ^ R * L * |Cs| := by ring
  have hG' : ‖Gam w T 1 - G₀‖ ≤ |CG| * T :=
    (hG T hTG).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hT0.le)
  calc ‖((κ * (T / (2 * π)) * ∑ n ∈ D.S T, D.v T n / n * E n : ℝ) : ℂ) - (Gam w T 1 - G₀) * (DS : ℂ)‖
      ≤ ‖((κ * (T / (2 * π)) * ∑ n ∈ D.S T, D.v T n / n * E n : ℝ) : ℂ)‖ + ‖(Gam w T 1 - G₀) * (DS : ℂ)‖ :=
        norm_sub_le _ _
    _ = |κ| * (T / (2 * π)) * |∑ n ∈ D.S T, D.v T n / n * E n| + ‖Gam w T 1 - G₀‖ * |DS| := by
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_mul, abs_of_pos (div_pos hT0 hπ)]
    _ ≤ |κ| * (T / (2 * π)) * (|Cn| * L * |Cs|) + |CG| * T * (2 ^ R * L * |Cs|) := by
        gcongr
    _ = (|κ| / (2 * π) * |Cn| * |Cs| + |CG| * 2 ^ R * |Cs|) * T * L := by ring

end NData

end Distinct67.WPD
end
end Src_Distinct67_WPD_Principal_Main

section Src_Distinct67_WPD_LongDev_LogPart

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace Distinct67.WPD
open LowBand BHB BHB.Red BHB.Arith
open D9.LongDevAux (Jk lgf dconv_eq_sum_S DB_lgf DB_kap2 reindex_S J_unit J_bound)

namespace LongDev
variable (D : NData)

def a1 (T : ℝ) : ℕ → ℝ := dconv (D.v T) BHB.MT.kap2

def zk (T : ℝ) (k n : ℕ) : ℝ := D.v T n * (Real.log n - Real.log k)

def a2 (T : ℝ) (k : ℕ) : ℕ → ℝ := dconv (zk D T k) lgf

theorem S_pos {T : ℝ} (hT : 2 ≤ T) : ∀ n ∈ D.S T, 0 < n :=
  fun n hn => BHB.Red.one_le_of_mem_Krange (D.hS T hT hn)

theorem v_zero {T : ℝ} (hT : 2 ≤ T) : D.v T 0 = 0 :=
  D.hv T 0 fun h => by have := S_pos D hT 0 h; omega

theorem abs_bcoef_le {T : ℝ} (hT : 1 < T) {k : ℕ} (hk : k ∈ Krange D.L.θ T) : |D.L.b T k| ≤ 1 :=
  LowBand.abs_b_le D.L D.hPb hT hk

theorem AV_split {T : ℝ} (hT : 2 ≤ T) {k : ℕ} (hk : 0 < k) (u : ℕ) :
    D.AV T k u = a1 D T u + a2 D T k u := by
  have hz2 : ∀ n, n ∉ D.S T → zk D T k n = 0 := fun n hn => by
    unfold zk; rw [D.hv T n hn, zero_mul]
  rw [a1, a2, dconv_eq_sum_S _ _ _ (D.hv T) (by simp [BHB.MT.kap2]) u,
    dconv_eq_sum_S _ _ _ hz2 (by simp [lgf]) u, ← Finset.sum_add_distrib]
  show (∑ n ∈ D.S T, if n ∣ u then D.v T n * acoefV k n (u / n) else 0) = _
  refine Finset.sum_congr rfl fun n hn => ?_
  split_ifs with hnu
  · rw [LowBand.PerKAux.acoefV_eq hk (S_pos D hT n hn)]
    unfold zk lgf
    ring
  · simp

theorem DB_v {T : ℝ} (hT : 2 ≤ T) : DB 2 D.M (D.v T) := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [v_zero D hT, abs_zero, dtau_zero_right, mul_zero]
  · have h1 : 1 ≤ dtau 2 n := one_le_dtau (by norm_num) hn.ne'
    have h2 : 1 ≤ (1 + Real.log n) ^ 2 := one_le_pow₀ (by linarith [Real.log_natCast_nonneg n])
    calc |D.v T n| ≤ D.M := D.hM.2 T hT n
      _ ≤ D.M * (1 + Real.log n) ^ 2 * dtau 2 n := by
          have := D.hM.1
          nlinarith [mul_le_mul h2 h1 zero_le_one (by positivity)]

theorem DB_zk {T : ℝ} (hT : 2 ≤ T) {k : ℕ} : DB 1 (D.M * (2 * (1 + Real.log k))) (zk D T k) := by
  intro n
  have hlk := Real.log_natCast_nonneg k
  have hM := D.hM.1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : zk D T k 0 = 0 := by unfold zk; rw [v_zero D hT, zero_mul]
    rw [h0, abs_zero, dtau_zero_right, mul_zero]
  · rw [dtau_one hn.ne', mul_one, pow_one]
    have hy := D.hM.2 T hT n
    have hln := Real.log_natCast_nonneg n
    have hd : |Real.log n - Real.log k| ≤ Real.log n + Real.log k := by
      rw [abs_le]; constructor <;> linarith
    unfold zk
    rw [abs_mul]
    calc |D.v T n| * |Real.log n - Real.log k| ≤ D.M * (Real.log n + Real.log k) :=
          mul_le_mul hy hd (abs_nonneg _) hM
      _ ≤ D.M * (2 * (1 + Real.log k)) * (1 + Real.log n) := by
          have hx : Real.log n + Real.log k ≤ 2 * (1 + Real.log k) * (1 + Real.log n) := by nlinarith
          have := mul_le_mul_of_nonneg_left hx hM
          linarith [show D.M * (2 * (1 + Real.log k)) * (1 + Real.log n) =
            D.M * (2 * (1 + Real.log k) * (1 + Real.log n)) by ring]

theorem inner_eq (w : Weight) {T : ℝ} (hT : 2 ≤ T) {k : ℕ} (hk : 1 ≤ k) :
    (∑' u : ℕ, (D.AV T k u : ℂ) * wtwo w.h T ((u : ℝ) / k)
      - ∑' u : ℕ, (D.AV T k u : ℂ) * wmean w.h T ((u : ℝ) / k) (rmean k u)) =
    (Dev w.h T (a1 D T) k 1 + Dev w.h T (a1 D T) k (-1)) +
      ∑ n ∈ D.S T, (zk D T k n : ℂ) * Jk w T k n := by
  have hT0 : 0 < T := by linarith
  have hlk := Real.log_natCast_nonneg k
  have hM := D.hM.1
  have h1 : DB (2 + 2) (D.M * 1) (a1 D T) :=
    (DB_v D hT).dconv DB_kap2 hM (by norm_num)
  have h2' : DB (1 + 2) (D.M * (2 * (1 + Real.log k)) * 1) (a2 D T k) :=
    (DB_zk D hT).dconv DB_lgf (by positivity) (by norm_num)
  have h2 : DB (2 + 2) (D.M * (2 * (1 + Real.log k)) * 1) (a2 D T k) :=
    h2'.mono (by norm_num) le_rfl (by positivity)
  have hAV : D.AV T k = fun u => a1 D T u + a2 D T k u := funext (AV_split D hT hk)
  have hDB : DB (2 + 2) (D.M * 1 + D.M * (2 * (1 + Real.log k)) * 1) (D.AV T k) := by
    rw [hAV]; exact h1.add h2
  rw [Asm.tsum_wtwo_sub_tsum_wmean w hDB hk hT0, hAV, Asm.Dev_add w h1 h2 hk hT0 (Or.inl rfl),
    Asm.Dev_add w h1 h2 hk hT0 (Or.inr rfl)]
  have h3 := Asm.tsum_wtwo_sub_tsum_wmean w h2 hk hT0
  obtain ⟨C1, hW1⟩ := LowBand.ArithAux.wtwo_decay w hT0 hk
  obtain ⟨C2, hW2⟩ := LowBand.ArithAux.wmean_decay w hT0 hk
  have hS : ∀ n ∈ D.S T, 1 ≤ n := S_pos D hT
  have hr1 := reindex_S hS (zk D T k) lgf (by norm_num) zero_le_one DB_lgf hk hT0
    (fun u : ℕ => wtwo w.h T ((u : ℝ) / k)) hW1
  have hr2 := reindex_S hS (zk D T k) lgf (by norm_num) zero_le_one DB_lgf hk hT0
    (fun u : ℕ => wmean w.h T ((u : ℝ) / k) (rmean k u)) hW2
  have hz2 : ∀ n, n ∉ D.S T → zk D T k n = 0 := fun n hn => by
    unfold zk; rw [D.hv T n hn, zero_mul]
  have ha2 : ∀ u, (∑ n ∈ D.S T, if n ∣ u then zk D T k n * lgf (u / n) else 0) = a2 D T k u :=
    fun u => (dconv_eq_sum_S _ _ _ hz2 (by simp [lgf]) u).symm
  simp only [ha2] at hr1 hr2
  have hlog : Dev w.h T (a2 D T k) k 1 + Dev w.h T (a2 D T k) k (-1) =
      ∑ n ∈ D.S T, (zk D T k n : ℂ) * Jk w T k n := by
    rw [← h3, ← hr1, ← hr2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold Jk
    ring
  rw [← hlog]
  ring

theorem LinV_sub_MainV_eq (w : Weight) {T : ℝ} (hT : 2 ≤ T) :
    D.LinV w T - D.MainV w T =
      ∑ k ∈ Krange D.L.θ T, ((D.L.b T k / k : ℝ) : ℂ) *
        (Dev w.h T (a1 D T) k 1 + Dev w.h T (a1 D T) k (-1)) +
      ∑ k ∈ Krange D.L.θ T, ((D.L.b T k / k : ℝ) : ℂ) *
        ∑ n ∈ D.S T, (zk D T k n : ℂ) * Jk w T k n := by
  unfold NData.LinV NData.MainV
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 := (Asm.mem_Krange hk).1
  rw [← mul_sub, inner_eq D w hT hk1, mul_add]

theorem log_part (w : Weight) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
    ‖∑ k ∈ Krange D.L.θ T, ((D.L.b T k / k : ℝ) : ℂ) *
      ∑ n ∈ D.S T, (zk D T k n : ℂ) * Jk w T k n‖ ≤ C * T := by
  obtain ⟨CJ0, hCJ00, hCJ⟩ := J_bound w
  set θ := D.L.θ with hθdef
  set H := max D.h θ with hHdef
  have hθ0 : (0 : ℝ) < θ := D.L.hθ
  have hθH : θ ≤ H := le_max_right _ _
  have hhH : D.h ≤ H := le_max_left _ _
  have hH1 : H < 1 := max_lt D.hh₁ (by linarith [D.L.hθ'])
  have hε : (0 : ℝ) < 1 - H := by linarith
  have hM0 := D.hM.1
  set CJ := CJ0 * (D.M + 1) with hCJdef
  have hCJ0 : 0 ≤ CJ := by positivity
  obtain ⟨T₁, _, hpow⟩ := eventually_rpow_neg_mul_log_pow_le hε 7
  refine ⟨480 * CJ, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1), eventually_ge_atTop T₁, eventually_ge_atTop 2,
    (tendsto_rpow_atTop hε).eventually_ge_atTop (2 * π)] with T he hT₁ hT2 hTε
  have hT0 : 0 < T := (Real.exp_pos 1).trans_le he
  have hL : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have hT1 : 1 < T := (Real.log_pos_iff hT0.le).mp (by linarith)
  have hTsplit : T ^ (1 - H) * T ^ H = T := by
    rw [← Real.rpow_add hT0]; norm_num
  have hTM : 2 * π * T ^ (H) ≤ T :=
    (mul_le_mul_of_nonneg_right hTε (by positivity)).trans_eq hTsplit
  have h2θT : T ^ (H) ≤ T :=
    (Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith)).trans_eq (Real.rpow_one T)
  have hθT : T ^ θ ≤ T ^ (H) := Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith)
  have hS : ∀ n ∈ D.S T, 1 ≤ n ∧ n ≤ ⌊T ^ H⌋₊ ∧ (n : ℝ) ≤ T ^ H := by
    intro n hn
    have hmem := D.hS T hT2 hn
    have h1 := BHB.Red.one_le_of_mem_Krange hmem
    have h2 : (n : ℝ) ≤ T ^ H := (BHB.Red.le_of_mem_Krange hT0.le hmem).trans
      (Real.rpow_le_rpow_of_exponent_le hT1.le hhH)
    exact ⟨h1, Nat.le_floor h2, h2⟩
  have hKr : ∀ k ∈ Krange D.L.θ T, 1 ≤ k ∧ (k : ℝ) ≤ T ^ θ ∧ k ≤ ⌊T ^ (H)⌋₊ := by
    intro k hk
    obtain ⟨h1, h2⟩ := Asm.mem_Krange hk
    exact ⟨h1, h2, Nat.le_floor (h2.trans hθT)⟩
  set M := ⌊T ^ (H)⌋₊ with hMdef
  set L := Real.log T with hLdef
  have hMnn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hcard : ((D.S T).card : ℝ) ≤ M := by
    have hsub : D.S T ⊆ Finset.Icc 1 M := fun n hn =>
      Finset.mem_Icc.mpr ⟨(hS n hn).1, (hS n hn).2.1⟩
    have h := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h
    exact_mod_cast (by omega : (D.S T).card ≤ M)

  have hterm : ∀ k ∈ Krange D.L.θ T, ‖((D.L.b T k / k : ℝ) : ℂ) *
      ∑ n ∈ D.S T, (zk D T k n : ℂ) * Jk w T k n‖ ≤ BHB.Arith.dtau 2 k ^ 2 / k * (30 * CJ * L ^ 3 * M) := by
    intro k hk
    obtain ⟨hk1, hkT, hkM⟩ := hKr k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hτ1 : 1 ≤ BHB.Arith.dtau 2 k ^ 2 := one_le_pow₀ (one_le_dtau (by norm_num) (by omega))
    have hRHS : 0 ≤ BHB.Arith.dtau 2 k ^ 2 / k * (30 * CJ * L ^ 3 * M) := by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hsq : Squarefree k
    · have hb : |D.L.b T k / k| ≤ 1 / k := by
        rw [abs_div, abs_of_pos hk0]
        exact div_le_div_of_nonneg_right (abs_bcoef_le D hT1 hk) hk0.le
      have hkT' : (k : ℝ) ≤ T := hkT.trans (hθT.trans h2θT)
      have hlk : Real.log k ≤ L := Real.log_le_log hk0 hkT'
      have hlk0 := Real.log_natCast_nonneg k
      have hn_bound : ∀ n ∈ D.S T, ‖(zk D T k n : ℂ) * Jk w T k n‖ ≤
          (if ¬ k ∣ n then 6 * CJ * L ^ 2 * (1 / |Real.sin (π * ((n : ℝ) / k))| + BHB.Arith.dtau 2 k ^ 2)
            else 0) := by
        intro n hn
        obtain ⟨hn1, _, hnT⟩ := hS n hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
        by_cases hkn : k ∣ n
        · rw [if_neg (not_not.mpr hkn), J_unit w T hk1 hkn, mul_zero, norm_zero]
        rw [if_pos hkn]
        have hpi : 0 < 2 * π * n := by positivity
        have hnT' : 2 * π * n ≤ T :=
          (mul_le_mul_of_nonneg_left hnT (by positivity)).trans hTM
        have hY : (k : ℝ) ≤ k * T / (2 * π * n) := by
          rw [le_div_iff₀ hpi]; exact mul_le_mul_of_nonneg_left hnT' hk0.le
        have h1 : (1 : ℝ) ≤ 2 * π * n := by
          have hp3 := Real.pi_gt_three
          have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
          calc (1 : ℝ) ≤ 2 * π * 1 := by linarith
            _ ≤ 2 * π * n := mul_le_mul_of_nonneg_left hn1' (by positivity)
        have hYle : k * T / (2 * π * n) ≤ T * T := by
          rw [div_le_iff₀ hpi]
          calc (k : ℝ) * T ≤ T * T := mul_le_mul_of_nonneg_right hkT' hT0.le
            _ ≤ T * T * (2 * π * n) := le_mul_of_one_le_right (by positivity) h1
        have hYpos : 0 < k * T / (2 * π * n) := by positivity
        have hlogY : 1 + Real.log (k * T / (2 * π * n)) ≤ 3 * L := by
          have h := Real.log_le_log hYpos hYle
          rw [Real.log_mul hT0.ne' hT0.ne'] at h
          linarith
        have hJb := hCJ T hT0 k n hk1 hn1 hsq hkn hY
        have hz : |zk D T k n| ≤ (D.M + 1) * L := by
          have hln : Real.log n ≤ L := Real.log_le_log hn0 (hnT.trans h2θT)
          have hln0 := Real.log_natCast_nonneg n
          unfold zk
          rw [abs_mul]
          have hd : |Real.log n - Real.log k| ≤ L := by
            rw [abs_le]; constructor <;> linarith
          exact mul_le_mul ((D.hM.2 T hT2 n).trans (by linarith)) hd (abs_nonneg _) (by linarith)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hX : 0 ≤ 1 / |Real.sin (π * ((n : ℝ) / k))| + BHB.Arith.dtau 2 k ^ 2 := by positivity
        calc |zk D T k n| * ‖Jk w T k n‖
            ≤ ((D.M + 1) * L) * (CJ0 * (3 * L) * (1 / |Real.sin (π * ((n : ℝ) / k))| + BHB.Arith.dtau 2 k ^ 2)) :=
              mul_le_mul hz (hJb.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlogY hCJ00) hX)) (norm_nonneg _) (by positivity)
          _ = 3 * CJ * L ^ 2 * (1 / |Real.sin (π * ((n : ℝ) / k))| + BHB.Arith.dtau 2 k ^ 2) := by
              rw [hCJdef]; ring
          _ ≤ 6 * CJ * L ^ 2 * (1 / |Real.sin (π * ((n : ℝ) / k))| + BHB.Arith.dtau 2 k ^ 2) := by
              have : 0 ≤ CJ * L ^ 2 * (1 / |Real.sin (π * ((n : ℝ) / k))| + BHB.Arith.dtau 2 k ^ 2) := by
                positivity
              nlinarith
      have hsp := ReflectedLog.label_spacing hk1 ((D.S T).filter (fun n => ¬ k ∣ n))
        (M := M) (fun p hp => ⟨(hS p (Finset.mem_filter.mp hp).1).2.1, (Finset.mem_filter.mp hp).2⟩)
      have hcf : (((D.S T).filter (fun n => ¬ k ∣ n)).card : ℝ) ≤ M :=
        (by exact_mod_cast Finset.card_filter_le _ _ : (((D.S T).filter (fun n => ¬ k ∣ n)).card : ℝ)
          ≤ (D.S T).card).trans hcard
      have hkM' : (k : ℝ) ≤ M := by exact_mod_cast hkM
      have hsum : ‖∑ n ∈ D.S T, (zk D T k n : ℂ) * Jk w T k n‖ ≤ 30 * CJ * L ^ 3 * M * BHB.Arith.dtau 2 k ^ 2 := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hn_bound).trans ?_)
        rw [← Finset.sum_filter, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
          nsmul_eq_mul]
        have h1 : (M + (k : ℝ)) * (1 + Real.log k) ≤ 4 * L * M := by
          calc (M + (k : ℝ)) * (1 + Real.log k) ≤ (2 * M) * (2 * L) :=
                mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
            _ = 4 * L * M := by ring
        have h2 : (((D.S T).filter (fun n => ¬ k ∣ n)).card : ℝ) * BHB.Arith.dtau 2 k ^ 2 ≤
            M * BHB.Arith.dtau 2 k ^ 2 := mul_le_mul_of_nonneg_right hcf (by positivity)
        have h3 : 6 * CJ * L ^ 2 * (4 * L * M + M * BHB.Arith.dtau 2 k ^ 2) ≤
            30 * CJ * L ^ 3 * M * BHB.Arith.dtau 2 k ^ 2 := by
          have hA : 4 * L * M ≤ 4 * L * M * BHB.Arith.dtau 2 k ^ 2 :=
            le_mul_of_one_le_right (by positivity) hτ1
          have hB : M * BHB.Arith.dtau 2 k ^ 2 ≤ L * (M * BHB.Arith.dtau 2 k ^ 2) :=
            le_mul_of_one_le_left (by positivity) hL
          have hC : 0 ≤ 6 * CJ * L ^ 2 := by positivity
          calc 6 * CJ * L ^ 2 * (4 * L * M + M * BHB.Arith.dtau 2 k ^ 2)
              ≤ 6 * CJ * L ^ 2 * (4 * L * M * BHB.Arith.dtau 2 k ^ 2 + L * (M * BHB.Arith.dtau 2 k ^ 2)) :=
                mul_le_mul_of_nonneg_left (add_le_add hA hB) hC
            _ = 30 * CJ * L ^ 3 * M * BHB.Arith.dtau 2 k ^ 2 := by ring
        refine le_trans ?_ h3
        exact mul_le_mul_of_nonneg_left (add_le_add (hsp.trans h1) h2) (by positivity)
      calc |D.L.b T k / k| * ‖∑ n ∈ D.S T, (zk D T k n : ℂ) * Jk w T k n‖
          ≤ 1 / k * (30 * CJ * L ^ 3 * M * BHB.Arith.dtau 2 k ^ 2) :=
            mul_le_mul hb hsum (norm_nonneg _) (by positivity)
        _ = BHB.Arith.dtau 2 k ^ 2 / k * (30 * CJ * L ^ 3 * M) := by ring
    · have hb0 : D.L.b T k = 0 := LowBand.b_eq_zero_of_not_squarefree D.L hsq
      rw [hb0, zero_div, abs_zero, zero_mul]
      exact hRHS

  have hKsum : ∑ k ∈ Krange D.L.θ T, BHB.Arith.dtau 2 k ^ 2 / k ≤ 16 * L ^ 4 := by
    have hN := sum_dtau_pow_div_le 2 2 ⌊T ^ θ⌋₊
    have hNle : ((⌊T ^ θ⌋₊ : ℕ) : ℝ) ≤ T :=
      (Nat.floor_le (by positivity)).trans (hθT.trans h2θT)
    have hlN : Real.log (⌊T ^ θ⌋₊ : ℕ) ≤ L := by
      rcases Nat.eq_zero_or_pos ⌊T ^ θ⌋₊ with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]; linarith
      · exact Real.log_le_log (by exact_mod_cast h) hNle
    have hlN0 := Real.log_natCast_nonneg ⌊T ^ θ⌋₊
    have h4 : (1 + Real.log (⌊T ^ θ⌋₊ : ℕ)) ^ (2 ^ 2) ≤ (2 * L) ^ 4 := by
      rw [show (2 : ℕ) ^ 2 = 4 by norm_num]
      exact pow_le_pow_left₀ (by linarith) (by linarith) 4
    have hK : Krange D.L.θ T = Finset.Icc 1 ⌊T ^ θ⌋₊ := rfl
    rw [hK]
    calc _ ≤ _ := hN
      _ ≤ (2 * L) ^ 4 := h4
      _ = 16 * L ^ 4 := by ring
  have hfin : L ^ 7 * M ≤ T := by
    have hM : (M : ℝ) ≤ T ^ (H) := Nat.floor_le (by positivity)
    have hp := hpow T hT₁
    have hsplit : T ^ (H) = T * T ^ (-(1 - H)) := by
      rw [← Real.rpow_one_add' hT0.le (by linarith)]
      norm_num
    calc L ^ 7 * M ≤ L ^ 7 * T ^ (H) := mul_le_mul_of_nonneg_left hM (by positivity)
      _ = T * (T ^ (-(1 - H)) * L ^ 7) := by rw [hsplit]; ring
      _ ≤ T * 1 := mul_le_mul_of_nonneg_left hp hT0.le
      _ = T := mul_one T
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_mul]
  calc (∑ k ∈ Krange D.L.θ T, BHB.Arith.dtau 2 k ^ 2 / k) * (30 * CJ * L ^ 3 * M)
      ≤ 16 * L ^ 4 * (30 * CJ * L ^ 3 * M) := mul_le_mul_of_nonneg_right hKsum (by positivity)
    _ = 480 * CJ * (L ^ 7 * M) := by ring
    _ ≤ 480 * CJ * T := mul_le_mul_of_nonneg_left hfin (by positivity)

end LongDev

end Distinct67.WPD
end
end Src_Distinct67_WPD_LongDev_LogPart

section Src_Distinct67_WPD_LongDev_LargeCond

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace Distinct67.WPD
open LowBand BHB BHB.Red BHB.Arith

namespace LongDev

theorem lcu_gen {θ' : ℝ} (hθ0 : 0 < θ') (hθ1 : θ' < 1 / 2) {H : ℝ → ℝ} (hH : Adm H) {θ₁ h : ℝ}
    (hcut : θ' + 5 * eps θ' ≤ θ₁) (hh : h ≤ 1 - 3 * eps θ') :
    ∃ (C : ℝ) (c : ℕ), 0 < C ∧ ∀ᶠ T in atTop, ∀ (v : ℕ → ℝ) (M : ℝ), 0 ≤ M → v 0 = 0 →
      (∀ n, |v n| ≤ M) → SuppGt (T ^ θ₁) v → SuppLe (T ^ h) v →
      LCU θ' H T (dconv v BHB.MT.kap2) (C * M * Real.log T ^ c) := by
  obtain ⟨C, T₀, c, hC, hband⟩ := D9.large_conductor_band_V hθ0 hθ1 H hH 2
  refine ⟨8 * C, c + 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop (Real.exp 1)] with T hT₀ he
  intro v M hM hv0 hvb hlowv hupv
  have hTpos : 0 < T := (Real.exp_pos 1).trans_le he
  have hL : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have hT1 : 1 ≤ T := (Real.log_nonneg_iff hTpos).mp (by linarith)
  have hX0 : X0 θ' T ≤ A0 θ' T * T ^ θ₁ := by
    unfold X0 A0
    rw [← Real.rpow_add hTpos]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  have hupA : SuppLe (A0 θ' T) v := D9.LargeCondAux.suppLe_mono hupv
    (Real.rpow_le_rpow_of_exponent_le hT1 hh)
  intro g r Q hg hr hQ hcap
  have hgn : g ≤ g * r * Q := (Nat.le_mul_of_pos_right g hr).trans (Nat.le_mul_of_pos_right (g*r) hQ)
  have hgT : (g:ℝ) ≤ T := (show (g:ℝ) ≤ (g*r*Q:ℕ) by exact_mod_cast hgn).trans
      (hcap.trans ((Real.rpow_le_rpow_of_exponent_le hT1 (hθ1.le.trans (by norm_num))).trans_eq
        (Real.rpow_one T)))
  have hg1 : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hglog : Real.log g ≤ Real.log T := Real.log_le_log (by linarith) hgT
  let b : ℕ → ℕ → ℝ := fun g₁ =>
    dconv (rd v g₁ (r * (g / g₁))) (rd BHB.MT.kap2 (g / g₁) r)
  let K : ℕ → ℝ := fun g₁ => C * M * (1 + Real.log (g / g₁ : ℕ)) ^ 2 * Real.log T ^ c
  have hdiv : ∀ g₁ ∈ g.divisors, 1 ≤ g₁ ∧ 1 ≤ g / g₁ ∧ g₁ ≤ g ∧ g / g₁ ≤ g := by
    intro g₁ hg₁
    have h1 := Nat.pos_of_mem_divisors hg₁
    exact ⟨h1, Nat.div_pos (Nat.divisor_le hg₁) h1, Nat.divisor_le hg₁, Nat.div_le_self _ _⟩
  have hdb : ∀ g₁ ∈ g.divisors, ∃ (s : ℕ) (B : ℝ), DB s B (b g₁) := by
    intro g₁ hg₁
    obtain ⟨_, h2, _, _⟩ := hdiv g₁ hg₁
    exact ⟨_, _, (D9.LargeCondAux.DB_rd_of_bdd hM hv0 hvb g₁
      (r * (g / g₁))).dconv (HighPrime.reduced_kap2_DB h2 r) hM (sq_nonneg _)⟩
  have hlcb : ∀ g₁ ∈ g.divisors, LCB θ' H T g (b g₁) (K g₁) := by
    intro g₁ hg₁
    obtain ⟨h1, h2, h3, _⟩ := hdiv g₁ hg₁
    have hg₁0 : (0:ℝ) < g₁ := by exact_mod_cast h1
    have hlow : SuppGt (T ^ θ₁ / g) (rd v g₁ (r * (g / g₁))) := by
      apply BHB.Arith.T2.suppGt_mono (hlowv.rd h1 _)
      exact div_le_div_of_nonneg_left (by positivity) hg₁0 (by exact_mod_cast h3)
    have hupp : SuppLe (A0 θ' T) (rd v g₁ (r * (g / g₁))) := by
      apply D9.LargeCondAux.suppLe_mono (hupA.rd h1 _)
      exact div_le_self (by unfold A0; positivity) (by exact_mod_cast h1)
    have := hband T hT₀ g (T ^ θ₁) M _ _ _ hg hM (sq_nonneg _) hX0
      (D9.LargeCondAux.DB_rd_of_bdd hM hv0 hvb g₁ _)
      (HighPrime.reduced_kap2_DB h2 r) hlow hupp
    simpa [K, b, mul_comm, mul_assoc, mul_left_comm] using this
  have hsum := LCB.sum hH hTpos g.divisors b K hdb hlcb
  have hrd : rd (dconv v BHB.MT.kap2) g r = fun m => ∑ g₁ ∈ g.divisors, b g₁ m :=
    rd_dconv v BHB.MT.kap2 hg r
  rw [hrd]
  have hKle : ∑ g₁ ∈ g.divisors, K g₁ ≤ wt g r * (8 * C * M * Real.log T ^ (c + 2)) := by
    have hterm : ∀ g₁ ∈ g.divisors, K g₁ ≤ 4 * C * M * Real.log T ^ (c + 2) := by
      intro g₁ hg₁
      obtain ⟨_, h2, _, h4⟩ := hdiv g₁ hg₁
      have hl0 := Real.log_natCast_nonneg (g / g₁)
      have hl : Real.log (g / g₁ : ℕ) ≤ Real.log T :=
        (Real.log_le_log (by exact_mod_cast h2) (by exact_mod_cast h4)).trans hglog
      have hsq : (1 + Real.log (g / g₁ : ℕ)) ^ 2 ≤ 4 * Real.log T ^ 2 := by nlinarith
      have hc0 : 0 ≤ Real.log T ^ c := pow_nonneg (by linarith) c
      calc K g₁ = C * M * (1 + Real.log (g / g₁ : ℕ)) ^ 2 * Real.log T ^ c := rfl
        _ ≤ C * M * (4 * Real.log T ^ 2) * Real.log T ^ c := by gcongr
        _ = 4 * C * M * Real.log T ^ (c + 2) := by rw [pow_add]; ring
    have hcard : (g.divisors.card : ℝ) ≤ wt g r := by
      rw [← dtau_two]
      have h1 : 1 ≤ dtau 2 g := one_le_dtau (by norm_num) (by omega)
      have h2 : 1 ≤ dtau 2 r := one_le_dtau (by norm_num) (by omega)
      unfold wt
      calc dtau 2 g = dtau 2 g ^ 1 * 1 := by ring
        _ ≤ dtau 2 g ^ 16 * dtau 2 r ^ 8 :=
          mul_le_mul (pow_le_pow_right₀ h1 (by norm_num)) (one_le_pow₀ h2) zero_le_one
            (by positivity)
    calc ∑ g₁ ∈ g.divisors, K g₁ ≤ ∑ _g₁ ∈ g.divisors, 4 * C * M * Real.log T ^ (c + 2) :=
          Finset.sum_le_sum hterm
      _ = (g.divisors.card : ℝ) * (4 * C * M * Real.log T ^ (c + 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ wt g r * (4 * C * M * Real.log T ^ (c + 2)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ wt g r * (8 * C * M * Real.log T ^ (c + 2)) := by
          have hw : 0 ≤ wt g r := by unfold wt; positivity
          have : 4 * C * M * Real.log T ^ (c + 2) ≤ 8 * C * M * Real.log T ^ (c + 2) := by
            have : 0 ≤ C * M * Real.log T ^ (c + 2) := by positivity
            nlinarith
          exact mul_le_mul_of_nonneg_left this hw
  refine (hsum r Q hr hQ hcap).trans ?_
  have hnn : 0 ≤ (r:ℝ) * T * (Q + (Q:ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ')) := by positivity
  calc (∑ g₁ ∈ g.divisors, K g₁) * (r * T * (Q + (Q:ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ')))
      ≤ (wt g r * (8 * C * M * Real.log T ^ (c + 2))) *
          (r * T * (Q + (Q:ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ'))) :=
        mul_le_mul_of_nonneg_right hKle hnn
    _ = 8 * C * M * Real.log T ^ (c + 2) * wt g r *
          (r * T * (Q + (Q:ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ'))) := by ring

end LongDev

end Distinct67.WPD
end
end Src_Distinct67_WPD_LongDev_LargeCond

section Src_Distinct67_WPD_LongDev_SCUSplit

noncomputable section
open Filter
open scoped BigOperators ArithmeticFunction Real

namespace Distinct67.WPD

namespace SCU

def Qset (d Z m : ℕ) : Finset ℕ :=
  m.primeFactors.filter fun p => m.factorization p = 1 ∧ ¬ p ∣ d ∧ Z < p

def Qsup (d Z m : ℕ) : ℕ := (Qset d Z m).sup id

def uu (T θ₁ : ℝ) (a : ℕ → ℝ) (d Dm m : ℕ) : ℝ :=
  if Nat.Coprime m Dm then (if T ^ θ₁ < ((d * m : ℕ) : ℝ) then a (d * m) else 0) else 0

def lo (T θ₁ : ℝ) (d Z m₀ : ℕ) : ℕ := max Z (max (Qsup d Z m₀) ⌊T ^ θ₁ / ((d * m₀ : ℕ) : ℝ)⌋₊)

def hi (T h : ℝ) (d m₀ : ℕ) : ℕ := ⌊T ^ h / ((d * m₀ : ℕ) : ℝ)⌋₊

open Classical in

def prange (T θ₁ h : ℝ) (d Dm Z m₀ : ℕ) : Finset ℕ :=
  (Finset.Ioc (lo T θ₁ d Z m₀) (hi T h d m₀)).filter fun p => p.Prime ∧ Nat.Coprime p (d * m₀ * Dm)

theorem le_Qsup {d Z m p : ℕ} (hp : p ∈ Qset d Z m) : p ≤ Qsup d Z m :=
  Finset.le_sup (f := id) hp

theorem Qsup_mem {d Z m : ℕ} (hg : (Qset d Z m).Nonempty) : Qsup d Z m ∈ Qset d Z m := by
  obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_sup _ hg id
  unfold Qsup; rw [he]; exact hp

theorem Qset_mul {d Z m₀ p : ℕ} (hm₀ : m₀ ≠ 0) (hp : p.Prime) (hpm : ¬ p ∣ m₀) (hpd : ¬ p ∣ d)
    (hZ : Z < p) : Qset d Z (m₀ * p) = insert p (Qset d Z m₀) := by
  have hfac : ∀ q, (m₀ * p).factorization q = m₀.factorization q + p.factorization q := by
    intro q; rw [Nat.factorization_mul hm₀ hp.ne_zero]; rfl
  have hpp : m₀.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpm
  ext q
  simp only [Qset, Finset.mem_filter, Finset.mem_insert, Nat.mem_primeFactors, hfac]
  constructor
  · rintro ⟨⟨hq, hqd, _⟩, h1, h2, h3⟩
    by_cases hqp : q = p
    · exact Or.inl hqp
    · right
      have hpq : p.factorization q = 0 := by
        rw [hp.factorization]; simp [Ne.symm hqp]
      rw [hpq, add_zero] at h1
      refine ⟨⟨hq, ?_, hm₀⟩, h1, h2, h3⟩
      exact (Nat.Prime.dvd_mul hq).mp hqd |>.resolve_right fun h =>
        hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
  · rintro (rfl | ⟨⟨hq, hqd, _⟩, h1, h2, h3⟩)
    · refine ⟨⟨hp, dvd_mul_left _ _, mul_ne_zero hm₀ hp.ne_zero⟩, ?_, hpd, hZ⟩
      rw [hpp, hp.factorization]; simp
    · have hqp : q ≠ p := fun h => hpm (h ▸ (Nat.dvd_of_mem_primeFactors
        (Nat.mem_primeFactors.mpr ⟨hq, hqd, hm₀⟩)))
      have hpq : p.factorization q = 0 := by
        rw [hp.factorization]; simp [Ne.symm hqp]
      refine ⟨⟨hq, Dvd.dvd.mul_right hqd p, mul_ne_zero hm₀ hp.ne_zero⟩, ?_, h2, h3⟩
      rw [hpq, add_zero]; exact h1

theorem Qsup_mul {d Z m₀ p : ℕ} (hm₀ : m₀ ≠ 0) (hp : p.Prime) (hpm : ¬ p ∣ m₀) (hpd : ¬ p ∣ d)
    (hZ : Z < p) (hlt : Qsup d Z m₀ < p) : Qsup d Z (m₀ * p) = p := by
  unfold Qsup
  rw [Qset_mul hm₀ hp hpm hpd hZ, Finset.sup_insert]
  exact max_eq_left (le_of_lt (by simpa [Qsup] using hlt))

theorem split_sum {T θ₁ h M : ℝ} {R : ℕ} {a : ℕ → ℝ} (hc : CondN h R M T a) (hT : 1 < T)
    (d Dm Z N : ℕ) (hd : 1 ≤ d) (hN : T ^ h ≤ N)
    (W : ℕ → ℝ → ℝ) (hW : ∀ m, 1 ≤ m → ∀ p, p.Prime → ¬ p ∣ m → a (p * m) = un T p * W m (un T p))
    (ψ : ℕ → ℂ) (hψ : ∀ x y, ψ (x * y) = ψ x * ψ y) (φ : ℕ → ℂ) :
    ∑ m ∈ Finset.Icc 1 N, (uu T θ₁ a d Dm m : ℂ) * ψ m * φ m =
      ∑ m₀ ∈ Finset.Icc 1 N, (if Nat.Coprime m₀ Dm then ψ m₀ else 0) *
        ∑ p ∈ prange T θ₁ h d Dm Z m₀, ((un T p * W (d * m₀) (un T p) : ℝ) : ℂ) * ψ p * φ (m₀ * p) +
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m => (Qset d Z m) = ∅), (uu T θ₁ a d Dm m : ℂ) * ψ m * φ m := by
  classical
  have hT0 : 0 < T := by linarith
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun m => (Qset d Z m).Nonempty)]
  have hbad : (Finset.Icc 1 N).filter (fun m => ¬ (Qset d Z m).Nonempty) =
      (Finset.Icc 1 N).filter (fun m => (Qset d Z m) = ∅) := by
    ext m; simp [Finset.not_nonempty_iff_eq_empty]
  rw [hbad]
  congr 1

  set c : ℕ → ℂ := fun m₀ => if Nat.Coprime m₀ Dm then ψ m₀ else 0
  set t : ℕ → ℕ → ℂ := fun m₀ p => ((un T p * W (d * m₀) (un T p) : ℝ) : ℂ) * ψ p * φ (m₀ * p)
  set g : ℕ → ℂ := fun m => (uu T θ₁ a d Dm m : ℂ) * ψ m * φ m
  have hpair : ∀ m₀ ∈ Finset.Icc 1 N, ∀ p ∈ prange T θ₁ h d Dm Z m₀,
      c m₀ * t m₀ p = g (m₀ * p) ∧ 1 ≤ m₀ * p ∧ m₀ * p ≤ N ∧ Qsup d Z (m₀ * p) = p ∧
        (Qset d Z (m₀ * p)).Nonempty := by
    intro m₀ hm₀ p hp
    have hm₀' := Finset.mem_Icc.mp hm₀
    have hp' := Finset.mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hp'.1
    obtain ⟨hpr, hcop⟩ := hp'.2
    have hm₀0 : m₀ ≠ 0 := by omega
    have hcop' := (Nat.Prime.coprime_iff_not_dvd hpr).mp hcop
    have hpd : ¬ p ∣ d := fun h => hcop' (Dvd.dvd.mul_right (Dvd.dvd.mul_right h m₀) Dm)
    have hpm : ¬ p ∣ m₀ := fun h => hcop' (Dvd.dvd.mul_right (Dvd.dvd.mul_left h d) Dm)
    have hpD : ¬ p ∣ Dm := fun h => hcop' (Dvd.dvd.mul_left h (d * m₀))
    have hZ : Z < p := lt_of_le_of_lt (le_max_left _ _) hlo
    have hQ : Qsup d Z m₀ < p := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hlo
    have hfl : ⌊T ^ θ₁ / ((d * m₀ : ℕ) : ℝ)⌋₊ < p :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hlo
    have hdm0 : (0 : ℝ) < ((d * m₀ : ℕ) : ℝ) := by
      have : 0 < d * m₀ := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    have hlow : T ^ θ₁ < ((d * m₀ * p : ℕ) : ℝ) := by
      have h1 := (Nat.floor_lt (div_nonneg (Real.rpow_nonneg hT0.le _) hdm0.le)).mp hfl
      rw [div_lt_iff₀ hdm0] at h1
      push_cast at h1 ⊢; linarith
    have hup : ((d * m₀ * p : ℕ) : ℝ) ≤ T ^ h := by
      have h1 := (Nat.le_floor_iff (div_nonneg (Real.rpow_nonneg hT0.le _) hdm0.le)).mp hhi
      rw [le_div_iff₀ hdm0] at h1
      push_cast at h1 ⊢; linarith
    have hmp1 : 1 ≤ m₀ * p := Nat.mul_pos (by omega) hpr.pos
    have hmpN : m₀ * p ≤ N := by
      have : ((m₀ * p : ℕ) : ℝ) ≤ ((d * m₀ * p : ℕ) : ℝ) := by
        have : m₀ * p ≤ d * m₀ * p := by
          rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
        exact_mod_cast this
      exact_mod_cast this.trans (hup.trans hN)
    refine ⟨?_, hmp1, hmpN, Qsup_mul hm₀0 hpr hpm hpd hZ hQ, ?_⟩
    · simp only [c, t, g, uu]
      have hcop2 : Nat.Coprime (m₀ * p) Dm ↔ Nat.Coprime m₀ Dm :=
        ⟨fun h => Nat.Coprime.coprime_mul_right h, fun h =>
          Nat.Coprime.mul_left h ((Nat.Prime.coprime_iff_not_dvd hpr).mpr hpD)⟩
      have hdm : d * (m₀ * p) = p * (d * m₀) := by ring
      have hW' := hW (d * m₀) (Nat.mul_pos (by omega) (by omega)) p hpr
        (fun h => (Nat.Prime.dvd_mul hpr).mp h |>.elim hpd hpm)
      by_cases hc0 : Nat.Coprime m₀ Dm
      · rw [if_pos hc0, if_pos (hcop2.mpr hc0), if_pos (by rw [← mul_assoc]; exact hlow), hdm, hW', hψ]
        push_cast; ring
      · rw [if_neg hc0, if_neg (fun h => hc0 (hcop2.mp h))]
        simp
    · rw [Qset_mul hm₀0 hpr hpm hpd hZ]; exact Finset.insert_nonempty _ _

  rw [show (∑ m₀ ∈ Finset.Icc 1 N, c m₀ * ∑ p ∈ prange T θ₁ h d Dm Z m₀, t m₀ p) =
      ∑ x ∈ (Finset.Icc 1 N).sigma (prange T θ₁ h d Dm Z), c x.1 * t x.1 x.2 by
    rw [Finset.sum_sigma]; simp_rw [Finset.mul_sum]]
  symm
  refine Finset.sum_bij_ne_zero (fun x _ _ => x.1 * x.2) ?_ ?_ ?_ ?_
  · intro x hx _
    obtain ⟨hx1, hx2⟩ := Finset.mem_sigma.mp hx
    obtain ⟨_, h1, h2, _, h4⟩ := hpair x.1 hx1 x.2 hx2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, h4⟩
  · intro x hx _ y hy _ he
    obtain ⟨hx1, hx2⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hy1, hy2⟩ := Finset.mem_sigma.mp hy
    have qx := (hpair x.1 hx1 x.2 hx2).2.2.2.1
    have qy := (hpair y.1 hy1 y.2 hy2).2.2.2.1
    have hp : x.2 = y.2 := by rw [← qx, ← qy, he]
    have hp0 : 0 < x.2 := (Finset.mem_filter.mp hx2).2.1.pos
    have hm : x.1 = y.1 := by
      rw [hp] at he
      exact Nat.eq_of_mul_eq_mul_right (hp ▸ hp0) he
    exact Sigma.ext hm (heq_of_eq hp)
  · intro m hm hg
    obtain ⟨hmF, hgood⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hmF
    have hm0 : m ≠ 0 := by omega
    set p := Qsup d Z m with hpdef
    have hpQ := Qsup_mem hgood
    rw [← hpdef] at hpQ
    have hpQ' := Finset.mem_filter.mp hpQ
    have hpf := hpQ'.1
    obtain ⟨hfac, hpd, hZ⟩ := hpQ'.2
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hpf
    set m₀ := m / p with hm₀def
    have hmm : m₀ * p = m := Nat.div_mul_cancel hpm
    have hm₀0 : m₀ ≠ 0 := by intro h; rw [h, zero_mul] at hmm; omega
    have hpm₀ : ¬ p ∣ m₀ := by
      intro h
      have h2 : p * p ∣ m := by rw [← hmm]; exact Nat.mul_dvd_mul_right h p
      have := (Nat.Prime.pow_dvd_iff_le_factorization hpr hm0).mp (by rw [sq]; exact h2)
      omega
    have hQ : Qsup d Z m₀ < p := by
      have hins := Qset_mul hm₀0 hpr hpm₀ hpd hZ
      rw [hmm] at hins
      have hnot : p ∉ Qset d Z m₀ := fun h =>
        hpm₀ (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1)
      unfold Qsup
      rw [Finset.sup_lt_iff (show (⊥ : ℕ) < p from hpr.pos)]
      intro q hq
      have hqm : q ∈ Qset d Z m := by rw [hins]; exact Finset.mem_insert_of_mem hq
      have hle : q ≤ p := le_Qsup hqm
      exact lt_of_le_of_ne hle (fun h => hnot (h ▸ hq))

    have hu : uu T θ₁ a d Dm m ≠ 0 := by
      intro h; apply hg; simp only [g, h]; simp
    simp only [uu] at hu
    split_ifs at hu with hcop hlow
    rotate_left
    · exact absurd rfl hu
    · exact absurd rfl hu
    have hsupp := (hc.supp _ hu).2.1
    have hpD : ¬ p ∣ Dm := fun h => (Nat.Prime.coprime_iff_not_dvd hpr).mp
      (Nat.Coprime.coprime_dvd_left hpm hcop) h
    have hdm0 : (0 : ℝ) < ((d * m₀ : ℕ) : ℝ) := by
      have : 0 < d * m₀ := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hm₀0)
      exact_mod_cast this
    have hdm : ((d * m : ℕ) : ℝ) = ((d * m₀ : ℕ) : ℝ) * p := by
      rw [← hmm]; push_cast; ring
    refine ⟨⟨m₀, p⟩, ?_, ?_, ?_⟩
    · refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm₀0,
        (Nat.div_le_self m p).trans hmN⟩, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hpr, ?_⟩⟩
      · refine max_lt hZ (max_lt hQ ?_)
        refine (Nat.floor_lt (div_nonneg (Real.rpow_nonneg hT0.le _) hdm0.le)).mpr ?_
        rw [div_lt_iff₀ hdm0]; rw [hdm] at hlow; linarith
      · refine Nat.le_floor ?_
        rw [le_div_iff₀ hdm0]; rw [hdm] at hsupp; linarith
      · refine (Nat.Prime.coprime_iff_not_dvd hpr).mpr fun h => ?_
        rcases (Nat.Prime.dvd_mul hpr).mp h with h1 | h1
        · rcases (Nat.Prime.dvd_mul hpr).mp h1 with h2 | h2
          · exact hpd h2
          · exact hpm₀ h2
        · exact hpD h1
    · have hx : (⟨m₀, p⟩ : (_ : ℕ) × ℕ) ∈ (Finset.Icc 1 N).sigma (prange T θ₁ h d Dm Z) := by
        refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm₀0,
          (Nat.div_le_self m p).trans hmN⟩, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hpr, ?_⟩⟩
        · refine max_lt hZ (max_lt hQ ?_)
          refine (Nat.floor_lt (div_nonneg (Real.rpow_nonneg hT0.le _) hdm0.le)).mpr ?_
          rw [div_lt_iff₀ hdm0]; rw [hdm] at hlow; linarith
        · refine Nat.le_floor ?_
          rw [le_div_iff₀ hdm0]; rw [hdm] at hsupp; linarith
        · refine (Nat.Prime.coprime_iff_not_dvd hpr).mpr fun h => ?_
          rcases (Nat.Prime.dvd_mul hpr).mp h with h1 | h1
          · rcases (Nat.Prime.dvd_mul hpr).mp h1 with h2 | h2
            · exact hpd h2
            · exact hpm₀ h2
          · exact hpD h1
      obtain ⟨hv, -⟩ := hpair m₀ (Finset.mem_sigma.mp hx).1 p (Finset.mem_sigma.mp hx).2
      simp only
      rw [hv, hmm]; exact hg
    · simp only; exact hmm
  · intro x hx _
    obtain ⟨hx1, hx2⟩ := Finset.mem_sigma.mp hx
    exact (hpair x.1 hx1 x.2 hx2).1

end SCU

end Distinct67.WPD
end
end Src_Distinct67_WPD_LongDev_SCUSplit

section Src_Distinct67_WPD_LongDev_SCUWindow

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace Distinct67.WPD
open LowBand BHB BHB.Red BHB.Arith ReflectedSmall

namespace SCU

theorem wvar_le (w : ℝ → ℝ) {Mw : ℝ} (hMw : 0 ≤ Mw) (hvar : eVariationOn w (Set.Ici 0) ≤ ENNReal.ofReal Mw)
    {D : ℝ} (hD : 0 < D) (a b : ℕ) (ha : 1 ≤ a) :
    ∑ i ∈ Finset.Ioc a (b - 1), |w (Real.log ((i : ℝ) + 1) / D) - w (Real.log i / D)| ≤ Mw := by
  set u : ℕ → ℝ := fun k => Real.log ((a : ℝ) + 1 + k) / D with hu
  have hmono : Monotone u := by
    intro k₁ k₂ hk
    have h1 : (0 : ℝ) < (a : ℝ) + 1 + k₁ := by positivity
    have h2 : ((a : ℝ) + 1 + k₁) ≤ (a : ℝ) + 1 + k₂ := by
      have : (k₁ : ℝ) ≤ k₂ := by exact_mod_cast hk
      linarith
    exact div_le_div_of_nonneg_right (Real.log_le_log h1 h2) hD.le
  have hmem : ∀ k, u k ∈ Set.Ici (0 : ℝ) := fun k =>
    div_nonneg (Real.log_nonneg (by have := (Nat.cast_nonneg (α := ℝ) k); linarith)) hD.le
  have hs := eVariationOn.sum_le (f := w) (n := b - 1 - a) hmono hmem
  have hconv : ∑ i ∈ Finset.range (b - 1 - a), edist (w (u (i + 1))) (w (u i)) =
      ENNReal.ofReal (∑ i ∈ Finset.range (b - 1 - a), |w (u (i + 1)) - w (u i)|) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [edist_dist, Real.dist_eq]
  rw [hconv] at hs
  have hs' := (ENNReal.ofReal_le_ofReal_iff hMw).mp (hs.trans hvar)
  have hre : ∑ i ∈ Finset.Ioc a (b - 1), |w (Real.log ((i : ℝ) + 1) / D) - w (Real.log i / D)| =
      ∑ i ∈ Finset.range (b - 1 - a), |w (u (i + 1)) - w (u i)| := by
    rcases Nat.lt_or_ge a (b - 1) with hlt | hge
    · have hI : Finset.Ioc a (b - 1) = Finset.Ico (a + 1) (b - 1 + 1) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
      rw [hI, Finset.sum_Ico_eq_sum_range]
      have hn : b - 1 + 1 - (a + 1) = b - 1 - a := by omega
      rw [hn]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [u]
      push_cast
      ring_nf
    · rw [Finset.Ioc_eq_empty (by omega), show b - 1 - a = 0 by omega]
      simp
  rw [hre]
  exact hs'

theorem taper_dyad_gen (P d : ℕ) (hP : 0 < P) (H : ℝ → ℝ) (hH : Adm H) :
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ q : ℕ, 0 < q →
      (q:ℝ) ≤ Real.log X^P → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ Dm : ℕ, 1 ≤ Dm →
      (Nat.log 2 Dm : ℝ) ≤ Real.log X ^ 2 →
      ∀ (a b : ℕ) (D v : ℝ), X ≤ a → a < b → (b:ℝ) ≤ 2*X →
        1 ≤ D → Real.log b ≤ D → 0 ≤ v →
        ∀ (w : ℝ → ℝ) (Mw : ℝ), 0 ≤ Mw → (∀ t, 0 ≤ t → |w t| ≤ Mw) →
          eVariationOn w (Set.Ici 0) ≤ ENNReal.ofReal Mw →
          ‖∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n Dm),
              (w (Real.log n/D)*H (v*n)) • primeTwist χ n‖ ≤
            C*Mw*(X/Real.log X^P)/(1+v*X)^d := by
  obtain ⟨C,X₀,hC,hX₀,hw⟩ := D9.prime_weighted_dyad_masked P hP
  obtain ⟨X₁,hX₁,he⟩ := eventually_rpow_neg_mul_log_pow_le (show (0:ℝ) < 1 by norm_num) (P+4)
  obtain ⟨C₀,h₀⟩ := hH.decay d
  obtain ⟨H',hd,_,hdec⟩ := hH.deriv
  obtain ⟨C₁,h₁⟩ := hdec (d+1)
  let K := 1+|C₀|+|C₁|
  have hK : 0 < K := by dsimp [K]; positivity
  have hK₀ : C₀ ≤ K := by dsimp [K]; linarith [le_abs_self C₀,abs_nonneg C₁]
  have hK₁ : C₁ ≤ K := by dsimp [K]; linarith [le_abs_self C₁,abs_nonneg C₀]
  refine ⟨(6*C+1)*K,max (max X₀ X₁) 8,by positivity,(le_max_right _ _).trans' (by norm_num),?_⟩
  intro X hX q hq hqX χ hχ Dm hDm hlogDm a b D v ha hab hb hD htop hv w Mw hMw hwb hvar
  have hX8 : 8 ≤ X := (le_max_right _ _).trans hX
  have hXX₀ : X₀ ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hXX₁ : X₁ ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hX₁' : 1 < X := by linarith
  have hXpos : 0 < X := by linarith
  have hDpos : 0 < D := by linarith
  have hbase : 0 < 1+v*X := by positivity
  have hLX := Real.log_pos hX₁'
  let U := K/(1+v*X)^d
  have hU : 0 ≤ U := by dsimp [U]; positivity
  let hf := fun y : ℝ => H (v*y)
  let hf' := fun y : ℝ => H' (v*y)*v
  have hpair (y : ℝ) (hy : y ∈ Set.Icc (a:ℝ) b) :
      |hf y| ≤ U ∧ HasDerivAt hf (hf' y) y ∧ |hf' y| ≤ U/X := by
    have hxy := ha.trans hy.1
    have hypos := hXpos.trans_le hxy
    have hbase' : 1+v*X ≤ 1+v*y := by gcongr
    have hp := pow_le_pow_left₀ hbase.le hbase' d
    have hH₀ : |H (v*y)| ≤ U := (h₀ _ (mul_nonneg hv hypos.le)).trans
      (div_le_div₀ hK.le hK₀ (pow_pos hbase _) hp)
    have hdH : |H' (v*y)| ≤ U/(1+v*X) := by
      dsimp [U]
      rw [div_div,← pow_succ]
      exact (h₁ _ (mul_nonneg hv hypos.le)).trans (div_le_div₀ hK.le hK₁ (pow_pos hbase _)
        (pow_le_pow_left₀ hbase.le hbase' _))
    have hd₁ : U/(1+v*X)*v ≤ U/X := by
      rw [le_div_iff₀ hXpos,mul_assoc,div_mul_eq_mul_div,div_le_iff₀ hbase]
      nlinarith only [hU]
    refine ⟨hH₀, ?_, ?_⟩
    · have inner : HasDerivAt (fun t : ℝ => v*t) v y := by simpa using (hasDerivAt_id y).const_mul v
      exact (hd (v*y)).comp y inner
    · dsimp [hf']
      rw [abs_mul, abs_of_nonneg hv]
      exact (mul_le_mul_of_nonneg_right hdH hv).trans hd₁
  have hvsum := D9.L3.variation_on_dyad hXpos ha hab hb hf hf' (fun y hy => (hpair y hy).1)
    (fun y hy => (hpair y hy).2.1) hU (fun y hy => (hpair y hy).2.2)
  have ha1 : 1 ≤ a := by
    have : (1:ℝ) ≤ a := by linarith
    exact_mod_cast this
  have hwv := wvar_le w hMw hvar hDpos a b ha1

  let f := fun y : ℝ => w (Real.log y/D)*H (v*y)
  have hwy : ∀ y : ℝ, 1 ≤ y → |w (Real.log y/D)| ≤ Mw := fun y hy =>
    hwb _ (div_nonneg (Real.log_nonneg hy) hDpos.le)
  have hfb : ∀ y ∈ Set.Icc (a:ℝ) b, |f y| ≤ Mw*U := by
    intro y hy
    have hy1 : 1 ≤ y := by have : (1:ℝ) ≤ a := by exact_mod_cast ha1
                           linarith [hy.1]
    show |w (Real.log y/D)*H (v*y)| ≤ Mw*U
    rw [abs_mul]
    exact mul_le_mul (hwy y hy1) (hpair y hy).1 (abs_nonneg _) hMw
  have hfvar : |f b|+|f (a+1)|+(∑ i ∈ Finset.Ioc a (b-1), |f ((i:ℝ)+1)-f i|) ≤ 6*Mw*U := by
    have hab' : (a:ℝ)+1 ≤ b := by exact_mod_cast hab
    have e1 := hfb b ⟨by exact_mod_cast hab.le, le_rfl⟩
    have e2 := hfb ((a:ℝ)+1) ⟨by linarith, hab'⟩
    have hstep : ∀ i ∈ Finset.Ioc a (b-1), |f ((i:ℝ)+1)-f i| ≤
        Mw*|hf ((i:ℝ)+1)-hf i| + U*|w (Real.log ((i:ℝ)+1)/D) - w (Real.log i/D)| := by
      intro i hi
      have hi' := Finset.mem_Ioc.mp hi
      have hlo : (a:ℝ) ≤ i := by exact_mod_cast hi'.1.le
      have hup : (i:ℝ)+1 ≤ b := by exact_mod_cast (show i+1 ≤ b by omega)
      have hi1 : (1:ℝ) ≤ i := by have : (1:ℝ) ≤ a := by exact_mod_cast ha1
                                 linarith
      have e : f ((i:ℝ)+1)-f i = w (Real.log ((i:ℝ)+1)/D)*(hf ((i:ℝ)+1)-hf i)
          + (w (Real.log ((i:ℝ)+1)/D) - w (Real.log i/D))*hf i := by
        simp only [f, hf]; ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hwy _ (by linarith)) (abs_nonneg _)
      · rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hpair i ⟨hlo, by linarith⟩).1 (abs_nonneg _)
    have hsum := Finset.sum_le_sum hstep
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hhv : ∑ i ∈ Finset.Ioc a (b-1), |hf ((i:ℝ)+1)-hf i| ≤ 3*U := by
      have := hvsum
      linarith [abs_nonneg (hf b), abs_nonneg (hf ((a:ℝ)+1))]
    have t1 := mul_le_mul_of_nonneg_left hhv hMw
    have t2 := mul_le_mul_of_nonneg_left hwv hU
    nlinarith
  have hMf : ∀ n ∈ Finset.Ioc a b, |(fun i : ℕ => f i) n| ≤ Mw*U := by
    intro n hn
    have hn' := Finset.mem_Ioc.mp hn
    exact hfb n ⟨by exact_mod_cast hn'.1.le,by exact_mod_cast hn'.2⟩
  have hm := hw X hXX₀ q hq hqX χ hχ Dm hDm a b (fun i => f i) (Mw*U) ha hab hb hMf
  push_cast at hm
  have hlog2 : Real.log (2*X) ≤ 2*Real.log X := by
    rw [← Real.log_rpow hXpos, Real.rpow_two]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hLX2 : 2 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h3 : Real.exp 1 * Real.exp 1 ≤ 2.7182818286 * 2.7182818286 :=
      mul_le_mul h1.le h1.le h0.le (by norm_num)
    linarith
  have hbig : 2*Real.log X^(P+3) ≤ X := by
    have h := he X hXX₁
    rw [Real.rpow_neg hXpos.le, Real.rpow_one, inv_mul_le_iff₀ hXpos, mul_one] at h
    calc 2*Real.log X^(P+3) ≤ Real.log X*Real.log X^(P+3) :=
          mul_le_mul_of_nonneg_right hLX2 (by positivity)
      _ = Real.log X^(P+4) := by ring
      _ ≤ X := h
  have hmask : (Nat.log 2 Dm : ℝ)*(Mw*U)*Real.log (2*X) ≤ Mw*U*(X/Real.log X^P) := by
    have h1 : (Nat.log 2 Dm : ℝ)*Real.log (2*X) ≤ Real.log X^2*(2*Real.log X) :=
      mul_le_mul hlogDm hlog2 (Real.log_nonneg (by linarith)) (by positivity)
    have h2 : Real.log X^2*(2*Real.log X) ≤ X/Real.log X^P := by
      rw [le_div_iff₀ (by positivity)]
      calc Real.log X^2*(2*Real.log X)*Real.log X^P = 2*Real.log X^(P+3) := by ring
        _ ≤ X := hbig
    calc (Nat.log 2 Dm : ℝ)*(Mw*U)*Real.log (2*X) = (Mw*U)*((Nat.log 2 Dm : ℝ)*Real.log (2*X)) := by ring
      _ ≤ (Mw*U)*(X/Real.log X^P) := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
  apply hm.trans
  calc
    _ ≤ (6*Mw*U)*(C*X/Real.log X^P)+Mw*U*(X/Real.log X^P) := by
      refine add_le_add (mul_le_mul_of_nonneg_right hfvar (by positivity)) hmask
    _ = _ := by dsimp [U]; ring

theorem taper_series_gen (P : ℕ) (hP : 0 < P) (H : ℝ → ℝ) (hH : Adm H) :
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ q : ℕ, 0 < q →
      (q:ℝ) ≤ Real.log X^P → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ Dm : ℕ, 1 ≤ Dm →
      (Nat.log 2 Dm : ℝ) ≤ Real.log X ^ 2 →
      ∀ (g r a b : ℕ) (D Y : ℝ), 1 ≤ g → X ≤ a → a < b → (b:ℝ) ≤ 2*X →
        1 ≤ D → Real.log b ≤ D → 1 ≤ Y →
        ∀ (w : ℝ → ℝ) (Mw : ℝ), 0 ≤ Mw → (∀ t, 0 ≤ t → |w t| ≤ Mw) →
          eVariationOn w (Set.Ici 0) ≤ ENNReal.ofReal Mw →
        Summable (fun j : ℕ => (rd BHB.MT.kap2 g r j : ℂ)*χ (j:ZMod q)*
          (∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n Dm),
            (w (Real.log n/D)*H (j/(X*Y)*n)) • primeTwist χ n)) ∧
        (∑' j : ℕ, ‖(rd BHB.MT.kap2 g r j : ℂ)*χ (j:ZMod q)*
          (∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n Dm),
            (w (Real.log n/D)*H (j/(X*Y)*n)) • primeTwist χ n)‖) ≤
          C*Mw*(1+Real.log g)^2*(X*Y)/Real.log X^P*(1+Real.log Y)^4 := by
  obtain ⟨C,X₀,hC,hX₀,h⟩ := taper_dyad_gen P 6 hP H hH
  obtain ⟨K,hK,hk⟩ := DB.tsum_decay_le 2
  refine ⟨C*K,X₀,mul_pos hC hK,hX₀,?_⟩
  intro X hX q hq hqx χ hχ Dm hDm hlD g r a b D Y hg ha hab hb hD ht hY w Mw hMw hwb hvar
  have hx : 0 < X := by linarith
  have hlog := Real.log_pos (show 1 < X by linarith)
  have hy : 0 < Y := by linarith
  let z := rd BHB.MT.kap2 g r
  have hz := HighPrime.reduced_kap2_DB hg r
  let B := C*Mw*(X/Real.log X^P)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hs₂ := hz.summable_decay (c:=1/Y) (by positivity)
  have hs : Summable (fun j : ℕ => |z j|/(1+j/Y)^6) := by
    apply Summable.of_nonneg_of_le (fun j => by positivity) _ hs₂
    intro j
    have hbase : 1 ≤ 1+(j:ℝ)/Y := le_add_of_nonneg_right (by positivity)
    rw [show 1+(1/Y)*(j:ℝ)=1+j/Y by ring]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (pow_le_pow_right₀ hbase (by decide : 2 ≤ 6))
  have hmajor (j : ℕ) :
      ‖(z j:ℂ)*χ (j:ZMod q)*(∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n Dm),
        (w (Real.log n/D)*H (j/(X*Y)*n)) • primeTwist χ n)‖ ≤ B*(|z j|/(1+j/Y)^6) := by
    have hp := h X hX q hq hqx χ hχ Dm hDm hlD a b D (j/(X*Y)) ha hab hb hD ht (by positivity) w Mw hMw
      hwb hvar
    rw [show (j:ℝ)/(X*Y)*X=j/Y by field_simp] at hp
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _))
      hp (norm_nonneg _) (abs_nonneg _)).trans_eq (by dsimp [B]; ring)
  have hs' := hs.mul_left B
  have hn := Summable.of_nonneg_of_le (fun j => norm_nonneg _) hmajor hs'
  refine ⟨hn.of_norm,?_⟩
  apply (hn.tsum_le_tsum hmajor hs').trans
  rw [tsum_mul_left]
  have hbd := hk ((1+Real.log g)^2) z (sq_nonneg _) hz Y hY
  exact (mul_le_mul_of_nonneg_left hbd hB).trans_eq (by dsimp [B]; ring)

def blk (H : ℝ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (g r Dm : ℕ) (w : ℝ → ℝ) (D S : ℝ) (a b j : ℕ) : ℂ :=
  (rd BHB.MT.kap2 g r j : ℂ) * χ (j : ZMod q) *
    ∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n Dm),
      (w (Real.log n / D) * H ((j : ℝ) / S * n)) • primeTwist χ n

theorem add_blk (H : ℝ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (g r Dm : ℕ) (w : ℝ → ℝ) (D S : ℝ)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (j : ℕ) :
    blk H χ g r Dm w D S a c j = blk H χ g r Dm w D S a b j + blk H χ g r Dm w D S b c j := by
  unfold blk
  rw [← Finset.Ioc_union_Ioc_eq_Ioc hab hbc, Finset.filter_union,
    Finset.sum_union (Finset.disjoint_filter_filter (Finset.Ioc_disjoint_Ioc_of_le le_rfl)), mul_add]

theorem blocks (H : ℝ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (g r Dm : ℕ) (w : ℝ → ℝ) (D S : ℝ)
    {b U : ℕ} (hb : 0 < b) {E : ℝ} (hE : 0 ≤ E)
    (he : ∀ a u : ℕ, b ≤ a → a < u → u ≤ U → u ≤ 2*a →
      Summable (blk H χ g r Dm w D S a u) ∧ ‖∑' j, blk H χ g r Dm w D S a u j‖ ≤ E) :
    Summable (blk H χ g r Dm w D S b U) ∧
      ‖∑' j, blk H χ g r Dm w D S b U j‖ ≤ (Nat.log 2 U+1:ℕ)*E := by
  have empty {x : ℕ} (hx : x ≤ b) : blk H χ g r Dm w D S b x=0 := by
    funext j; simp [blk,Finset.Ioc_eq_empty_of_le hx]
  have hi (n x : ℕ) (hx : x ≤ U) (hn : x ≤ 2^n*b) :
      Summable (blk H χ g r Dm w D S b x) ∧ ‖∑' j, blk H χ g r Dm w D S b x j‖ ≤ (n:ℝ)*E := by
    induction n generalizing x with
    | zero =>
      rw [empty (by simpa using hn)]
      exact ⟨summable_zero,by simp⟩
    | succ n ih =>
      let a := 2^n*b
      by_cases hh : x ≤ a
      · obtain ⟨hs,hh'⟩ := ih x hx hh
        exact ⟨hs,hh'.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hE)⟩
      have hax := lt_of_not_ge hh
      have hba : b ≤ a := by
        dsimp [a]; exact Nat.le_mul_of_pos_left b (by positivity)
      have hxn : x ≤ 2*a := by simpa only [a,pow_succ,mul_assoc,mul_left_comm,mul_comm] using hn
      obtain ⟨ha,ha'⟩ := ih a (hax.le.trans hx) le_rfl
      obtain ⟨hc,hc'⟩ := he a x hba hax hx hxn
      have hf := (ha.hasSum.add hc.hasSum).congr_fun
        (fun j => add_blk H χ g r Dm w D S hba hax.le j)
      exact ⟨hf.summable,hf.tsum_eq ▸ (norm_add_le ..).trans ((add_le_add ha' hc').trans_eq
        (by push_cast; ring))⟩
  exact hi (Nat.log 2 U+1) U le_rfl ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) U).le.trans
    (Nat.le_mul_of_pos_right _ hb))

theorem window_gen (A B : ℕ) {H : ℝ → ℝ} (hH : Adm H) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ (w : ℝ → ℝ) (Mw : ℝ), 0 ≤ Mw → (∀ t, 0 ≤ t → |w t| ≤ Mw) →
      eVariationOn w (Set.Ici 0) ≤ ENNReal.ofReal Mw →
      ∀ (g r Dm q : ℕ) (χ : DirichletCharacter ℂ q) (S : ℝ) (b₀ U : ℕ),
      1 ≤ g → (g:ℝ) ≤ T → 1 ≤ Dm → (Dm:ℝ) ≤ T ^ 3 → 0 < q → (q:ℝ) ≤ Real.log T ^ A → χ ≠ 1 →
      T ^ c ≤ (b₀ : ℝ) → (U : ℝ) ≤ S → (U : ℝ) ≤ T → 0 ≤ S → S ≤ T ^ 2 →
      Summable (blk H χ g r Dm w (Real.log T) S b₀ U) ∧
        ‖∑' j, blk H χ g r Dm w (Real.log T) S b₀ U j‖ ≤ K * Mw * S / Real.log T ^ (B+1) := by
  let P := A+B+8
  have hP : 0 < P := by dsimp [P]; omega
  obtain ⟨C,X₀,hC,hX₀,hdy⟩ := taper_series_gen P hP H hH
  let κ : ℝ := max 1 (1 / c)
  have hκ : 1 ≤ κ := le_max_left _ _
  have hκc : 1 ≤ κ * c := by
    have : 1 / c ≤ κ := le_max_right _ _
    rw [div_le_iff₀ hc] at this; linarith
  let K₀ := 324*κ^P*C
  have hK₀ : 0 < K₀ := by dsimp [K₀]; positivity
  refine ⟨3*K₀,by positivity,?_⟩
  filter_upwards [Filter.eventually_gt_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop (max (κ^P) (6*κ^2)),
    (tendsto_rpow_atTop hc).eventually_ge_atTop (max X₀ 2)]
    with T hT₁ hbig hx
  intro w Mw hMw hwb hvar g r Dm q χ S b₀ U hg hgT hDm hDmT hq hqL hχ hb₀ hUS hUT hS0 hST
  let L := Real.log T
  have hT₀ : 0 < T := by linarith
  have hκP : κ^P ≤ L := (le_max_left _ _).trans hbig
  have hκ2 : 6*κ^2 ≤ L := (le_max_right _ _).trans hbig
  have hL : 1 ≤ L := (one_le_pow₀ hκ).trans hκP
  have hL₀ : 0 < L := by linarith
  have hX₀T : X₀ ≤ T^c := (le_max_left _ _).trans hx
  have h2T : 2 ≤ T^c := (le_max_right _ _).trans hx
  have hb : 0 < b₀ := by exact_mod_cast (show (0:ℝ) < b₀ by linarith)

  by_cases hUb : U ≤ b₀
  · have hz : blk H χ g r Dm w L S b₀ U = 0 := by
      funext j; simp [blk, Finset.Ioc_eq_empty_of_le hUb]
    rw [hz]
    refine ⟨summable_zero, ?_⟩
    simp only [Pi.zero_apply, tsum_zero, norm_zero]
    positivity
  have hUb' : b₀ < U := lt_of_not_ge hUb
  have hS : 0 < S := by
    have : (1:ℝ) ≤ U := by exact_mod_cast (hb.trans hUb')
    linarith
  have hJ : ((Nat.log 2 U+1:ℕ):ℝ) ≤ 3*L := by
    have := D9.L3.natLog_le hT₁.le hUT
    push_cast; dsimp [L]; linarith
  have hDmlog : (Nat.log 2 Dm : ℝ) ≤ 6*L := by
    have hT3 : (1:ℝ) ≤ T ^ 3 := one_le_pow₀ hT₁.le
    have h := D9.L3.natLog_le hT3 hDmT
    rw [Real.log_pow] at h
    push_cast at h; dsimp [L]; linarith
  let E := K₀*Mw*S/L^(B+2)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hlocal (a u : ℕ) (hba : b₀ ≤ a) (hau : a < u) (hu : u ≤ U) (hua : u ≤ 2*a) :
      Summable (blk H χ g r Dm w L S a u) ∧ ‖∑' j, blk H χ g r Dm w L S a u j‖ ≤ E := by
    have hax : T^c ≤ (a:ℝ) := hb₀.trans (by exact_mod_cast hba)
    have ha₀ : (0:ℝ) < a := (Real.rpow_pos_of_pos hT₀ _).trans_le hax
    have ha₁ : (1:ℝ) ≤ a := by linarith
    have hla := Real.log_le_log (Real.rpow_pos_of_pos hT₀ _) hax
    rw [Real.log_rpow hT₀] at hla
    have hl : L ≤ κ*Real.log a := by
      have : κ * (c * L) ≤ κ * Real.log a := mul_le_mul_of_nonneg_left hla (by linarith)
      dsimp [L] at this ⊢; nlinarith
    have hla₀ : 0 < Real.log a := by
      have : 0 < κ*Real.log a := by linarith
      exact pos_of_mul_pos_right this (by linarith)
    have hq' : (q:ℝ) ≤ Real.log a^P := by
      have he : L^A*κ^P ≤ L^P := (mul_le_mul_of_nonneg_left hκP (pow_nonneg hL₀.le A)).trans
        (by rw [← pow_succ]; exact pow_le_pow_right₀ hL (by dsimp [P]; omega))
      have hpow := pow_le_pow_left₀ hL₀.le hl P
      rw [mul_pow] at hpow
      apply hqL.trans
      exact (le_of_mul_le_mul_right (he.trans (hpow.trans_eq (mul_comm ..))) (by positivity : 0 < κ^P))
    have hDm' : (Nat.log 2 Dm : ℝ) ≤ Real.log a^2 := by
      have h1 : 6*L*κ^2 ≤ L^2 := by nlinarith
      have h2 : L^2 ≤ κ^2*Real.log a^2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hL₀.le hl 2
      have h3 : 6*L ≤ Real.log a^2 := by
        have : 6*L*κ^2 ≤ Real.log a^2*κ^2 := by linarith
        exact le_of_mul_le_mul_right this (by positivity)
      linarith
    have hYu : 1 ≤ S/a := (one_le_div ha₀).mpr
      ((show (a:ℝ) ≤ U by exact_mod_cast hau.le.trans hu).trans hUS)
    have hlogu : Real.log u ≤ L := by
      have hu' : (u:ℝ) ≤ T := (show (u:ℝ) ≤ U by exact_mod_cast hu).trans hUT
      exact Real.log_le_log (by exact_mod_cast (hb.trans_le (hba.trans hau.le))) hu'
    have hd := hdy a (hX₀T.trans hax) q hq hq' χ hχ Dm hDm hDm' g r a u L (S/a) hg le_rfl hau
      (by exact_mod_cast hua) hL hlogu hYu w Mw hMw hwb hvar
    have hcancel : (a:ℝ)*(S/a)=S := by field_simp
    rw [hcancel] at hd
    refine ⟨hd.1,(norm_tsum_le_tsum_norm hd.1.norm).trans (hd.2.trans ?_)⟩
    have hglog : 1+Real.log g ≤ 2*L := by
      have := Real.log_le_log (by exact_mod_cast hg) hgT; dsimp [L]; linarith
    have hylog : 1+Real.log (S/a) ≤ 3*L := by
      have hz := Real.log_le_log (div_pos hS ha₀) ((div_le_self hS.le ha₁).trans hST)
      rw [Real.log_pow] at hz; dsimp [L]; push_cast at hz; linarith
    have hden : L^(B+8) ≤ κ^P * (Real.log a)^P := by
      rw [← mul_pow]
      exact (pow_le_pow_right₀ hL (by dsimp [P]; omega)).trans (pow_le_pow_left₀ hL₀.le hl P)
    have hratio : S/Real.log a^P ≤ κ^P*S/L^(B+8) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hh := mul_le_mul_of_nonneg_left hden hS.le
      nlinarith only [hh]
    calc
      _ = C*Mw*(1+Real.log g)^2*(S/Real.log a^P)*(1+Real.log (S/a))^4 := by ring
      _ ≤ C*Mw*(2*L)^2*(κ^P*S/L^(B+8))*(3*L)^4 := by
        apply mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (by positivity [Real.log_natCast_nonneg g]) hglog 2) (by positivity))
          hratio (by positivity) (by positivity)) (pow_le_pow_left₀
            (by positivity [Real.log_nonneg hYu]) hylog 4)
          (by positivity) (by positivity)
      _ = E := by
        dsimp only [E,K₀]; rw [show B+8 = (B+2)+6 by ring, pow_add]; field_simp; ring
  obtain ⟨hsum,hwin⟩ := blocks H χ g r Dm w L S hb hE hlocal
  refine ⟨hsum,hwin.trans ?_⟩
  calc ((Nat.log 2 U+1:ℕ):ℝ)*E ≤ 3*L*E := mul_le_mul_of_nonneg_right hJ hE
    _ = 3*K₀*Mw*S/L^(B+1) := by dsimp [E]; rw [pow_succ]; field_simp

end SCU

end Distinct67.WPD
end
end Src_Distinct67_WPD_LongDev_SCUWindow

section Src_Distinct67_WPD_LongDev_SCUBad

noncomputable section
open Filter
open scoped BigOperators ArithmeticFunction Real

namespace Distinct67.WPD

namespace SCU

def B1 (d Z m : ℕ) : Prop := ∃ p ∈ d.primeFactors, Z < p ∧ p ∣ m

def B2 (Z m : ℕ) : Prop := ∃ p, p.Prime ∧ 2 ≤ m.factorization p ∧ Z < p ^ m.factorization p

theorem bad_structure {T θ₁ θ' h M : ℝ} {R R' : ℕ} {a : ℕ → ℝ} (hc : CondN h R M T a) (hT : 1 < T)
    (hRR : R ≤ R') (hR' : 1 ≤ R') {d Dm Z m : ℕ} (hd : 1 ≤ d) (hdT : (d : ℝ) ≤ T ^ θ')
    (hZ : (Z : ℝ) ≤ T ^ ((θ₁ - θ') / R')) (hθ : θ' ≤ θ₁)
    (hm : 1 ≤ m) (hu : uu T θ₁ a d Dm m ≠ 0) (hQ : Qset d Z m = ∅) : B1 d Z m ∨ B2 Z m := by
  have hT0 : 0 < T := by linarith
  simp only [uu] at hu
  split_ifs at hu with hcop hlow
  rotate_left
  · exact absurd rfl hu
  · exact absurd rfl hu
  have hcard : m.primeFactors.card ≤ R :=
    (Finset.card_le_card (Nat.primeFactors_mono (Dvd.intro_left d rfl)
      (Nat.mul_ne_zero (by omega) (by omega)))).trans (hc.supp _ hu).2.2
  set Z' : ℝ := T ^ ((θ₁ - θ') / R') with hZ'
  have hZ'1 : 1 ≤ Z' := Real.one_le_rpow hT.le (div_nonneg (by linarith) (by positivity))

  have hbig : ∃ p ∈ m.primeFactors, Z' < ((p ^ m.factorization p : ℕ) : ℝ) := by
    by_contra hno
    push Not at hno
    have hprod : (m : ℝ) ≤ Z' ^ m.primeFactors.card := by
      have hm' : (m : ℝ) = ∏ p ∈ m.primeFactors, ((p ^ m.factorization p : ℕ) : ℝ) := by
        conv_lhs => rw [Nat.prod_primeFactors_pow_factorization (by omega : m ≠ 0)]
        push_cast; rfl
      rw [hm', ← Finset.prod_const]
      exact Finset.prod_le_prod (fun p _ => by positivity) hno
    have hpow : Z' ^ m.primeFactors.card ≤ T ^ (θ₁ - θ') := by
      calc Z' ^ m.primeFactors.card ≤ Z' ^ R' := pow_le_pow_right₀ hZ'1 (hcard.trans hRR)
        _ = T ^ (θ₁ - θ') := by
          rw [hZ', ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
          congr 1; field_simp
    have hdm : T ^ θ₁ < (d : ℝ) * m := by push_cast at hlow; exact hlow
    have hlow' : T ^ θ' * T ^ (θ₁ - θ') = T ^ θ₁ := by
      rw [← Real.rpow_add hT0]; ring_nf
    have : (d : ℝ) * m ≤ T ^ θ' * T ^ (θ₁ - θ') :=
      mul_le_mul hdT (hprod.trans hpow) (Nat.cast_nonneg _) (Real.rpow_nonneg hT0.le _)
    linarith
  obtain ⟨p, hp, hpv⟩ := hbig
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hv1 : 1 ≤ m.factorization p := by
    rw [← Nat.support_factorization] at hp
    exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
  have hZp : Z < p ^ m.factorization p := by
    have : (Z : ℝ) < ((p ^ m.factorization p : ℕ) : ℝ) := lt_of_le_of_lt hZ hpv
    exact_mod_cast this
  rcases Nat.lt_or_ge (m.factorization p) 2 with hv | hv
  · have hv' : m.factorization p = 1 := by omega
    rw [hv', pow_one] at hZp
    left
    by_contra hnot
    have hpd : ¬ p ∣ d := fun hpd => hnot ⟨p, Nat.mem_primeFactors.mpr ⟨hpp, hpd, by omega⟩, hZp,
      Nat.dvd_of_mem_primeFactors hp⟩
    have : p ∈ Qset d Z m := Finset.mem_filter.mpr ⟨hp, hv', hpd, hZp⟩
    rw [hQ] at this
    exact absurd this (Finset.notMem_empty p)
  · right; exact ⟨p, hpp, hv, hZp⟩

theorem sum_multiples_le {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    ∑ m ∈ (Finset.Icc 1 N).filter (fun m => k ∣ m), (1 : ℝ) / m ≤ (1 + Real.log N) / k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have himg : (Finset.Icc 1 N).filter (fun m => k ∣ m) = (Finset.Icc 1 (N / k)).image (fun i => k * i) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨i, rfl⟩⟩
      refine ⟨i, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos i with h | h
        · rw [h, mul_zero] at h1; omega
        · exact h
      · exact (Nat.le_div_iff_mul_le hk).mpr (by rw [mul_comm]; exact h2)
    · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hk h1, ?_⟩, dvd_mul_right k i⟩
      have := (Nat.le_div_iff_mul_le hk).mp h2
      rw [mul_comm]; exact this
  rw [himg, Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hk hxy)]
  have h1 : ∑ i ∈ Finset.Icc 1 (N / k), (1 : ℝ) / ((k * i : ℕ) : ℝ) =
      (1 / k) * ∑ i ∈ Finset.Icc 1 (N / k), (1 : ℝ) / i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; field_simp
  rw [h1, div_eq_mul_one_div (1 + Real.log N), mul_comm (1 + Real.log N)]
  refine mul_le_mul_of_nonneg_left ((BHB.Arith.sum_Icc_one_div_le_one_add_log _).trans ?_) (by positivity)
  have : Real.log ((N / k : ℕ) : ℝ) ≤ Real.log N := by
    rcases Nat.eq_zero_or_pos (N / k) with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg N
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast Nat.div_le_self N k)
  linarith

theorem exists_exp {p Z : ℕ} (hp : 2 ≤ p) : ∃ e, 2 ≤ e ∧ Z < p ^ e :=
  ⟨Z + 2, by omega, lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_left hp _ |>.trans' (by
    exact Nat.pow_le_pow_right (by norm_num) (by omega)))⟩

open Classical in

def ee (p Z : ℕ) : ℕ := if h : 2 ≤ p then Nat.find (exists_exp (Z := Z) h) else 2

theorem ee_spec {p Z : ℕ} (hp : 2 ≤ p) : 2 ≤ ee p Z ∧ Z < p ^ ee p Z := by
  classical
  unfold ee; rw [dif_pos hp]; exact Nat.find_spec (exists_exp hp)

theorem ee_le {p Z v : ℕ} (hp : 2 ≤ p) (hv : 2 ≤ v) (hZ : Z < p ^ v) : ee p Z ≤ v := by
  classical
  unfold ee; rw [dif_pos hp]; exact Nat.find_min' (exists_exp hp) ⟨hv, hZ⟩

theorem sum_min_le {Z : ℕ} (hZ : 1 ≤ Z) (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, min ((1 : ℝ) / (n : ℝ) ^ 2) (1 / Z) ≤ 3 / Real.sqrt Z := by
  set K := Nat.sqrt Z
  have hZ0 : (0 : ℝ) < Z := by exact_mod_cast hZ
  have hs0 : 0 < Real.sqrt Z := Real.sqrt_pos.mpr hZ0
  have hK : (K : ℝ) ≤ Real.sqrt Z := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) hZ0.le]; exact_mod_cast Nat.sqrt_le' Z
  have hK1 : Real.sqrt Z < K + 1 := by
    rw [Real.sqrt_lt' (by positivity)]; exact_mod_cast Nat.lt_succ_sqrt' Z
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 N) (fun n => n ≤ K)]
  have h1 : ∑ n ∈ (Finset.Icc 2 N).filter (fun n => n ≤ K), min ((1 : ℝ) / (n : ℝ) ^ 2) (1 / Z) ≤
      1 / Real.sqrt Z := by
    calc _ ≤ ∑ n ∈ (Finset.Icc 2 N).filter (fun n => n ≤ K), (1 : ℝ) / Z :=
          Finset.sum_le_sum fun n _ => min_le_right _ _
      _ = (((Finset.Icc 2 N).filter (fun n => n ≤ K)).card : ℝ) * (1 / Z) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ K * (1 / Z) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : ((Finset.Icc 2 N).filter (fun n => n ≤ K)) ⊆ Finset.Icc 1 K := by
            intro n hn
            have h := Finset.mem_filter.mp hn
            exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp h.1).1; omega, h.2⟩
          have hc := Finset.card_le_card this
          rw [Nat.card_Icc] at hc
          exact_mod_cast (by omega : ((Finset.Icc 2 N).filter (fun n => n ≤ K)).card ≤ K)
      _ ≤ Real.sqrt Z * (1 / Z) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = 1 / Real.sqrt Z := by
          have h := Real.mul_self_sqrt hZ0.le
          calc Real.sqrt Z * (1 / Z) = Real.sqrt Z / (Real.sqrt Z * Real.sqrt Z) := by rw [h]; ring
            _ = 1 / Real.sqrt Z := by field_simp
  have h2 : ∑ n ∈ (Finset.Icc 2 N).filter (fun n => ¬ n ≤ K), min ((1 : ℝ) / (n : ℝ) ^ 2) (1 / Z) ≤
      2 / Real.sqrt Z := by
    calc _ ≤ ∑ n ∈ Finset.Ioo K (N + 1), ((n : ℝ) ^ 2)⁻¹ := by
          refine (Finset.sum_le_sum fun n _ => (min_le_left _ _).trans_eq (one_div _)).trans ?_
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => by positivity
          intro n hn
          have h := Finset.mem_filter.mp hn
          exact Finset.mem_Ioo.mpr ⟨by omega, by have := (Finset.mem_Icc.mp h.1).2; omega⟩
      _ ≤ 2 / (K + 1) := sum_Ioo_inv_sq_le K (N + 1)
      _ ≤ 2 / Real.sqrt Z := div_le_div_of_nonneg_left (by norm_num) hs0 hK1.le
  calc _ ≤ 1 / Real.sqrt Z + 2 / Real.sqrt Z := add_le_add h1 h2
    _ = 3 / Real.sqrt Z := by ring

open Classical in

theorem bad_sum_le {d Z : ℕ} (hZ : 1 ≤ Z) (N : ℕ) :
    ∑ m ∈ (Finset.Icc 1 N).filter (fun m => B1 d Z m ∨ B2 Z m), (1 : ℝ) / m ≤
      (1 + Real.log N) * (d.primeFactors.card / Z + 3 / Real.sqrt Z) := by
  classical
  have hZ0 : (0 : ℝ) < Z := by exact_mod_cast hZ
  have hL : 0 ≤ 1 + Real.log N := by have := Real.log_natCast_nonneg N; linarith
  set F := Finset.Icc 1 N
  set P1 := d.primeFactors.filter (fun p => Z < p)
  set P2 := (Finset.Icc 2 N).filter Nat.Prime
  have hpt : ∀ m ∈ F, (if B1 d Z m ∨ B2 Z m then (1 : ℝ) / m else 0) ≤
      ∑ p ∈ P1, (if p ∣ m then (1 : ℝ) / m else 0) +
        ∑ p ∈ P2, (if p ^ ee p Z ∣ m then (1 : ℝ) / m else 0) := by
    intro m hm
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hmN := (Finset.mem_Icc.mp hm).2
    have hnn : 0 ≤ (1 : ℝ) / m := by positivity
    split_ifs with hB
    · rcases hB with ⟨p, hp, hZp, hpm⟩ | ⟨p, hpp, hv, hZp⟩
      · have hpP : p ∈ P1 := Finset.mem_filter.mpr ⟨hp, hZp⟩
        have h1 : (1 : ℝ) / m ≤ ∑ q ∈ P1, (if q ∣ m then (1 : ℝ) / m else 0) :=
          (Finset.single_le_sum (f := fun q => if q ∣ m then (1 : ℝ) / m else 0)
            (fun q _ => by split_ifs <;> simp) hpP).trans_eq' (by rw [if_pos hpm])
        have h2 : 0 ≤ ∑ q ∈ P2, (if q ^ ee q Z ∣ m then (1 : ℝ) / m else 0) :=
          Finset.sum_nonneg fun q _ => by split_ifs <;> simp
        linarith
      · have hpm : p ∣ m := by
          have : m.factorization p ≠ 0 := by omega
          exact Nat.dvd_of_factorization_pos this
        have hpN : p ≤ N := (Nat.le_of_dvd (by omega) hpm).trans hmN
        have hpP : p ∈ P2 := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.two_le, hpN⟩, hpp⟩
        have hdiv : p ^ ee p Z ∣ m := by
          have hle := ee_le hpp.two_le hv hZp
          exact (pow_dvd_pow p hle).trans (Nat.ordProj_dvd m p)
        have h1 : (1 : ℝ) / m ≤ ∑ q ∈ P2, (if q ^ ee q Z ∣ m then (1 : ℝ) / m else 0) :=
          (Finset.single_le_sum (f := fun q => if q ^ ee q Z ∣ m then (1 : ℝ) / m else 0)
            (fun q _ => by split_ifs <;> simp) hpP).trans_eq' (by rw [if_pos hdiv])
        have h2 : 0 ≤ ∑ q ∈ P1, (if q ∣ m then (1 : ℝ) / m else 0) :=
          Finset.sum_nonneg fun q _ => by split_ifs <;> simp
        linarith
    · exact add_nonneg (Finset.sum_nonneg fun q _ => by split_ifs <;> simp)
        (Finset.sum_nonneg fun q _ => by split_ifs <;> simp)
  rw [Finset.sum_filter]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := F)]
  have hA : ∑ p ∈ P1, ∑ m ∈ F, (if p ∣ m then (1 : ℝ) / m else 0) ≤
      (1 + Real.log N) * (d.primeFactors.card / Z) := by
    calc _ ≤ ∑ p ∈ P1, (1 + Real.log N) / Z := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp' := Finset.mem_filter.mp hp
          have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp'.1).one_lt.le
          rw [← Finset.sum_filter]
          refine (sum_multiples_le hp1 N).trans ?_
          exact div_le_div_of_nonneg_left hL hZ0 (by exact_mod_cast hp'.2.le)
      _ = (P1.card : ℝ) * ((1 + Real.log N) / Z) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d.primeFactors.card : ℝ) * ((1 + Real.log N) / Z) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
      _ = (1 + Real.log N) * (d.primeFactors.card / Z) := by ring
  have hB : ∑ p ∈ P2, ∑ m ∈ F, (if p ^ ee p Z ∣ m then (1 : ℝ) / m else 0) ≤
      (1 + Real.log N) * (3 / Real.sqrt Z) := by
    calc _ ≤ ∑ p ∈ P2, (1 + Real.log N) * min ((1 : ℝ) / (p : ℝ) ^ 2) (1 / Z) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpp := (Finset.mem_filter.mp hp).2
          obtain ⟨he2, heZ⟩ := ee_spec (Z := Z) hpp.two_le
          rw [← Finset.sum_filter]
          refine (sum_multiples_le (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hpp.ne_zero)) N).trans ?_
          rw [div_eq_mul_one_div]
          refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) hL
          · have : (p : ℝ) ^ 2 ≤ ((p ^ ee p Z : ℕ) : ℝ) := by
              push_cast; exact pow_le_pow_right₀ (by exact_mod_cast hpp.one_lt.le) he2
            exact div_le_div_of_nonneg_left (by norm_num) (by have := hpp.pos; positivity) this
          · exact div_le_div_of_nonneg_left (by norm_num) hZ0 (by exact_mod_cast heZ.le)
      _ = (1 + Real.log N) * ∑ p ∈ P2, min ((1 : ℝ) / (p : ℝ) ^ 2) (1 / Z) := by rw [Finset.mul_sum]
      _ ≤ (1 + Real.log N) * ∑ n ∈ Finset.Icc 2 N, min ((1 : ℝ) / (n : ℝ) ^ 2) (1 / Z) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun n _ _ => le_min (by positivity) (by positivity)) hL
      _ ≤ (1 + Real.log N) * (3 / Real.sqrt Z) := mul_le_mul_of_nonneg_left (sum_min_le hZ N) hL
  calc _ ≤ (1 + Real.log N) * (d.primeFactors.card / Z) + (1 + Real.log N) * (3 / Real.sqrt Z) :=
        add_le_add hA hB
    _ = _ := by ring

end SCU

end Distinct67.WPD
end
end Src_Distinct67_WPD_LongDev_SCUBad

section Src_Distinct67_WPD_LongDev_SCUParts

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace Distinct67.WPD
open LowBand BHB BHB.Red BHB.Arith ReflectedSmall

namespace SCU

theorem prange_sum_eq {T θ₁ h S : ℝ} (hT : 1 < T) (hS : 0 < S) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (H : ℝ → ℝ) (Wf : ℝ → ℝ) (d Dm Z m₀ j : ℕ) (hm₀ : 1 ≤ m₀) :
    ∑ p ∈ prange T θ₁ h d Dm Z m₀, ((un T p * Wf (un T p) : ℝ) : ℂ) * χ (p : ZMod q) *
        (H (1 / S * j * ((m₀ * p : ℕ) : ℝ)) : ℂ) =
      (1 / Real.log T : ℂ) * ∑ p ∈ (Finset.Ioc (lo T θ₁ d Z m₀) (hi T h d m₀)).filter
          (fun p => Nat.Coprime p (d * m₀ * Dm)),
        (Wf (Real.log p / Real.log T) * H ((j : ℝ) / (S / m₀) * p)) • primeTwist χ p := by
  classical
  have hL : 0 < Real.log T := Real.log_pos hT
  have hm₀' : (0 : ℝ) < m₀ := by exact_mod_cast hm₀
  rw [Finset.mul_sum]
  have hsub : prange T θ₁ h d Dm Z m₀ ⊆ (Finset.Ioc (lo T θ₁ d Z m₀) (hi T h d m₀)).filter
      (fun p => Nat.Coprime p (d * m₀ * Dm)) := by
    intro p hp
    have h := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨h.1, h.2.2⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hpp := (Finset.mem_filter.mp hp).2.1
    have harg : 1 / S * j * ((m₀ * p : ℕ) : ℝ) = (j : ℝ) / (S / m₀) * p := by
      push_cast; field_simp
    simp only [primeTwist, if_pos hpp, Complex.real_smul, un, harg]
    push_cast
    field_simp
  · intro p hp hnot
    have h := Finset.mem_filter.mp hp
    have hnp : ¬ p.Prime := fun hpr => hnot (Finset.mem_filter.mpr ⟨h.1, hpr, h.2⟩)
    simp [primeTwist, hnp]

theorem bad_part {H : ℝ → ℝ} {C₀ : ℝ} (hC₀ : ∀ x : ℝ, 0 ≤ x → |H x| ≤ C₀ / (1 + x) ^ 6) {Kd : ℝ}
    (hkd : ∀ (B : ℝ) (a : ℕ → ℝ), 0 ≤ B → DB 2 B a → ∀ X : ℝ, 1 ≤ X →
      ∑' n : ℕ, |a n| / (1 + n / X) ^ (2 * 2 + 2) ≤ Kd * B * X * (1 + Real.log X) ^ (2 * 2))
    {κ : ℕ → ℝ} {Bk : ℝ} (hBk : 0 ≤ Bk) (hκ : DB 2 Bk κ) {S : ℝ} (hS : 0 < S) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (Bset : Finset ℕ) (u : ℕ → ℝ) (hB1 : ∀ m ∈ Bset, 1 ≤ m)
    (hBS : ∀ m ∈ Bset, (m : ℝ) ≤ π * S) :
    Summable (fun j : ℕ => (κ j : ℂ) * χ (j : ZMod q) *
        ∑ m ∈ Bset, (u m : ℂ) * χ (m : ZMod q) * (H (1 / S * j * m) : ℂ)) ∧
    ‖∑' j : ℕ, (κ j : ℂ) * χ (j : ZMod q) *
        ∑ m ∈ Bset, (u m : ℂ) * χ (m : ZMod q) * (H (1 / S * j * m) : ℂ)‖ ≤
      ∑ m ∈ Bset, |u m| * (C₀ * (Kd * Bk * (π * S / m) * (1 + Real.log (π * S / m)) ^ 4)) := by
  have hC₀0 : 0 ≤ C₀ := by
    have := hC₀ 0 le_rfl
    have h1 : (0 : ℝ) ≤ C₀ / (1 + 0) ^ 6 := (abs_nonneg _).trans this
    simpa using h1

  have hone : ∀ m ∈ Bset, Summable (fun j : ℕ => (κ j : ℂ) * χ (j : ZMod q) *
      ((u m : ℂ) * χ (m : ZMod q) * (H (1 / S * j * m) : ℂ))) ∧
      ∑' j : ℕ, ‖(κ j : ℂ) * χ (j : ZMod q) * ((u m : ℂ) * χ (m : ZMod q) * (H (1 / S * j * m) : ℂ))‖ ≤
        |u m| * (C₀ * (Kd * Bk * (π * S / m) * (1 + Real.log (π * S / m)) ^ 4)) := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hB1 m hm
    set X := π * S / m with hX
    have hX1 : 1 ≤ X := by rw [hX, le_div_iff₀ (by linarith)]; linarith [hBS m hm]
    have hX0 : 0 < X := by linarith
    have hs₂ := hκ.summable_decay (c := 1 / X) (by positivity)
    have hs : Summable (fun j : ℕ => |κ j| / (1 + j / X) ^ 6) := by
      apply Summable.of_nonneg_of_le (fun j => by positivity) _ hs₂
      intro j
      have hbase : 1 ≤ 1 + (j : ℝ) / X := le_add_of_nonneg_right (by positivity)
      rw [show 1 + 1 / X * (j : ℝ) = 1 + j / X by ring]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        (pow_le_pow_right₀ hbase (by decide : 2 ≤ 6))
    have hmaj : ∀ j : ℕ, ‖(κ j : ℂ) * χ (j : ZMod q) * ((u m : ℂ) * χ (m : ZMod q) *
        (H (1 / S * j * m) : ℂ))‖ ≤ (|u m| * C₀) * (|κ j| / (1 + j / X) ^ 6) := by
      intro j
      have hj0 : 0 ≤ 1 / S * j * m := by positivity
      have hH := hC₀ _ hj0
      have hcmp : 1 + (j : ℝ) / X ≤ 1 + 1 / S * j * m := by
        have : (j : ℝ) / X ≤ 1 / S * j * m := by
          rw [hX, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
          have hπ1 : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
          have : (0 : ℝ) ≤ j * m := by positivity
          field_simp
          nlinarith
        linarith
      have hH' : |H (1 / S * j * m)| ≤ C₀ / (1 + j / X) ^ 6 :=
        hH.trans (div_le_div_of_nonneg_left hC₀0 (by positivity) (pow_le_pow_left₀ (by positivity) hcmp 6))
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      have hχ1 := χ.norm_le_one (j : ZMod q)
      have hχ2 := χ.norm_le_one (m : ZMod q)
      calc |κ j| * ‖χ (j : ZMod q)‖ * (|u m| * ‖χ (m : ZMod q)‖ * |H (1 / S * j * m)|)
          ≤ |κ j| * 1 * (|u m| * 1 * (C₀ / (1 + j / X) ^ 6)) := by gcongr
        _ = (|u m| * C₀) * (|κ j| / (1 + j / X) ^ 6) := by ring
    have hsn := (hs.mul_left (|u m| * C₀))
    have hn := Summable.of_nonneg_of_le (fun j => norm_nonneg _) hmaj hsn
    refine ⟨hn.of_norm, (hn.tsum_le_tsum hmaj hsn).trans ?_⟩
    rw [tsum_mul_left]
    have hb := hkd Bk κ hBk hκ X hX1
    norm_num at hb
    calc |u m| * C₀ * ∑' j : ℕ, |κ j| / (1 + j / X) ^ 6 ≤ |u m| * C₀ * (Kd * Bk * X * (1 + Real.log X) ^ 4) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by ring
  have hsum : Summable (fun j : ℕ => (κ j : ℂ) * χ (j : ZMod q) *
      ∑ m ∈ Bset, (u m : ℂ) * χ (m : ZMod q) * (H (1 / S * j * m) : ℂ)) := by
    have := summable_sum (s := Bset) fun m hm => (hone m hm).1
    convert this using 2 with j
    rw [Finset.mul_sum]
  refine ⟨hsum, ?_⟩
  have heq : ∑' j : ℕ, (κ j : ℂ) * χ (j : ZMod q) *
      ∑ m ∈ Bset, (u m : ℂ) * χ (m : ZMod q) * (H (1 / S * j * m) : ℂ) =
      ∑ m ∈ Bset, ∑' j : ℕ, (κ j : ℂ) * χ (j : ZMod q) * ((u m : ℂ) * χ (m : ZMod q) * (H (1 / S * j * m) : ℂ)) := by
    rw [← Summable.tsum_finsetSum fun m hm => (hone m hm).1]
    refine tsum_congr fun j => ?_
    rw [Finset.mul_sum]
  rw [heq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  exact (norm_tsum_le_tsum_norm (hone m hm).1.norm).trans (hone m hm).2

end SCU

end Distinct67.WPD
end
end Src_Distinct67_WPD_LongDev_SCUParts

section Src_Distinct67_WPD_LongDev_SCUArith

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace Distinct67.WPD
open LowBand BHB BHB.Red BHB.Arith

namespace LongDev

theorem bad_final {T L S Mb C₀ Kd Bk τ : ℝ} {B : ℕ} {d Z N : ℕ} (u : ℕ → ℝ) (Bset : Finset ℕ)
    (hT1 : 1 < T) (hLdef : L = Real.log T) (hL3 : 3 ≤ L) (hLC : Mb * |C₀| * Kd * (3240 * π) + 3 ≤ L)
    (hC₀0 : 0 ≤ C₀) (hKd : 0 < Kd) (hMb : 0 ≤ Mb) (hBk0 : 0 ≤ Bk) (hBk : Bk ≤ (1 + L) ^ 2)
    (hS : 0 < S) (hS2 : S ≤ T ^ 2) (hNT : (N : ℝ) ≤ T) (hBF : Bset ⊆ Finset.Icc 1 N)
    (hBS : ∀ m ∈ Bset, (m : ℝ) ≤ π * S) (hu : ∀ m ∈ Bset, |u m| ≤ Mb)
    (hstruct : ∀ m ∈ Bset, u m ≠ 0 → SCU.B1 d Z m ∨ SCU.B2 Z m)
    (hZ1 : 1 ≤ Z) (hτ1 : 1 ≤ τ) (hτZ : τ ≤ (Z : ℝ)) (hτs : τ ≤ Real.sqrt Z)
    (hω : (d.primeFactors.card : ℝ) ≤ 2 * L) (hpow : τ⁻¹ * L ^ (B + 11) ≤ 1) :
    ∑ m ∈ Bset, |u m| * (C₀ * (Kd * Bk * (π * S / m) * (1 + Real.log (π * S / m)) ^ 4)) ≤
      S / L ^ (B + 2) := by
  classical
  have hT0 : 0 < T := by linarith
  have hL0 : 0 < L := by linarith
  set Q := Mb * C₀ * Kd * (1 + L) ^ 2 * π * (3 * L) ^ 4 with hQ
  have hQ0 : 0 ≤ Q := by positivity

  have hstep : ∀ m ∈ Bset, |u m| * (C₀ * (Kd * Bk * (π * S / m) * (1 + Real.log (π * S / m)) ^ 4)) ≤
      if SCU.B1 d Z m ∨ SCU.B2 Z m then Q * S * (1 / m) else 0 := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp (hBF hm)).1
    have hX1 : 1 ≤ π * S / m := by rw [le_div_iff₀ (by linarith)]; linarith [hBS m hm]
    have hlog0 : 0 ≤ Real.log (π * S / m) := Real.log_nonneg hX1
    have hlogX : 1 + Real.log (π * S / m) ≤ 3 * L := by
      have h1 : Real.log (π * S / m) ≤ Real.log (4 * T ^ 2) :=
        Real.log_le_log (by linarith) ((div_le_self (by positivity) hm1).trans
          (mul_le_mul Real.pi_le_four hS2 hS.le (by norm_num)))
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
      have h4 : Real.log 4 < 1.4 := by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        have := Real.log_two_lt_d9; push_cast; linarith
      rw [hLdef]; push_cast at h1; linarith
    by_cases hu0 : u m = 0
    · rw [hu0, abs_zero, zero_mul]; split_ifs <;> positivity
    rw [if_pos (hstruct m hm hu0)]
    have hY : (1 + Real.log (π * S / m)) ^ 4 ≤ (3 * L) ^ 4 := pow_le_pow_left₀ (by linarith) hlogX 4
    calc |u m| * (C₀ * (Kd * Bk * (π * S / m) * (1 + Real.log (π * S / m)) ^ 4))
        ≤ Mb * (C₀ * (Kd * (1 + L) ^ 2 * (π * S / m) * (3 * L) ^ 4)) := by
          gcongr
          · exact hu m hm
      _ = Q * S * (1 / m) := by rw [hQ]; field_simp
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [← Finset.sum_filter]
  have hsub : Bset.filter (fun m => SCU.B1 d Z m ∨ SCU.B2 Z m) ⊆
      (Finset.Icc 1 N).filter (fun m => SCU.B1 d Z m ∨ SCU.B2 Z m) := Finset.filter_subset_filter _ hBF
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => by positivity).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (SCU.bad_sum_le hZ1 N) (by positivity)).trans ?_
  have hlogN : 1 + Real.log N ≤ 2 * L := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; linarith
    · have := Real.log_le_log (by exact_mod_cast h0) hNT; rw [hLdef]; linarith
  have hτ0 : 0 < τ := by linarith
  have hZ0 : (0 : ℝ) < Z := by linarith
  have hsq0 : 0 < Real.sqrt Z := by linarith
  have hfrac : (d.primeFactors.card : ℝ) / Z + 3 / Real.sqrt Z ≤ 3 * L * τ⁻¹ := by
    have h1 : (d.primeFactors.card : ℝ) / Z ≤ 2 * L * τ⁻¹ := by
      rw [div_le_iff₀ hZ0]
      calc (d.primeFactors.card : ℝ) ≤ 2 * L := hω
        _ ≤ 2 * L * τ⁻¹ * Z := by
            rw [mul_assoc]; refine le_mul_of_one_le_right (by positivity) ?_
            rw [← div_eq_inv_mul, le_div_iff₀ hτ0]; linarith [hτZ]
    have h2 : 3 / Real.sqrt Z ≤ 3 * τ⁻¹ := by
      rw [div_le_iff₀ hsq0, mul_assoc]
      refine le_mul_of_one_le_right (by norm_num) ?_
      rw [← div_eq_inv_mul, le_div_iff₀ hτ0]; linarith
    nlinarith [inv_pos.mpr hτ0]
  have hQb : Q ≤ Mb * |C₀| * Kd * (324 * π) * L ^ 6 := by
    have h1 : (1 + L) ^ 2 ≤ 4 * L ^ 2 := by nlinarith
    rw [hQ]
    have hc : C₀ ≤ |C₀| := le_abs_self _
    calc Mb * C₀ * Kd * (1 + L) ^ 2 * π * (3 * L) ^ 4 ≤ Mb * |C₀| * Kd * (4 * L ^ 2) * π * (3 * L) ^ 4 := by
          gcongr
      _ = Mb * |C₀| * Kd * (324 * π) * L ^ 6 := by ring
  set P := Mb * |C₀| * Kd * (324 * π) with hP
  have hP0 : 0 ≤ P := by positivity
  have hPL : 6 * P ≤ L := by rw [hP]; nlinarith [Real.pi_pos]
  calc Q * S * ((1 + Real.log N) * ((d.primeFactors.card : ℝ) / Z + 3 / Real.sqrt Z))
      ≤ P * L ^ 6 * S * (2 * L * (3 * L * τ⁻¹)) := by
        gcongr
    _ = 6 * P * S * (τ⁻¹ * L ^ 8) := by ring
    _ ≤ 6 * P * S * (L ^ (B + 3))⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hk : τ⁻¹ * L ^ 8 * L ^ (B + 3) ≤ 1 := by
          have : τ⁻¹ * L ^ 8 * L ^ (B + 3) = τ⁻¹ * L ^ (B + 11) := by ring
          rw [this]; exact hpow
        have hLp : 0 < L ^ (B + 3) := by positivity
        calc τ⁻¹ * L ^ 8 = (τ⁻¹ * L ^ 8 * L ^ (B + 3)) * (L ^ (B + 3))⁻¹ := by field_simp
          _ ≤ 1 * (L ^ (B + 3))⁻¹ := mul_le_mul_of_nonneg_right hk (by positivity)
          _ = (L ^ (B + 3))⁻¹ := one_mul _
    _ ≤ S / L ^ (B + 2) := by
        rw [show B + 3 = B + 2 + 1 by ring, pow_succ, mul_inv, div_eq_mul_inv]
        have : 6 * P * S * ((L ^ (B + 2))⁻¹ * L⁻¹) = S * (L ^ (B + 2))⁻¹ * (6 * P * L⁻¹) := by ring
        rw [this]
        refine mul_le_of_le_one_right (by positivity) ?_
        rw [mul_inv_le_iff₀ hL0]; linarith

end LongDev

end Distinct67.WPD
end
end Src_Distinct67_WPD_LongDev_SCUArith
