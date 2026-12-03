/- Public analytic layer from Kristian Muri Knausgård's Lean development "A formal proof, assuming the
   Riemann hypothesis, that at least 85.669% of the zeros of the Riemann zeta function are distinct"
   (28 November 2026, Apache-2.0), split by source section into modules for separate compilation.
   NOTICE.md reproduces the original notice and credits and records the one modified line.
   Redistributed by Michael Devine, mike@circumjovial.com, https://circumjovial.com
   SPDX-License-Identifier: Apache-2.0 -/
import PublicLayer022
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section Src_BHB_MainTP_Twisted

open MeasureTheory Complex
open scoped BigOperators Nat Real

noncomputable section

namespace BHB.MTP

open BHB.MT

def PhiT (h : ℝ → ℝ) (q : ℕ) (Y : ℝ) (α ν β s : ℂ) : ℂ :=
  Ht h s * (Y : ℂ) ^ s * Zsh α ν β s * Thq α ν β q s

theorem Vsh_eq_line_integral (w : Weight) {q : ℕ} (hq : Squarefree q) {Y : ℝ} (hY : 0 < Y)
    {α ν β : ℂ} (hα : ‖α‖ ≤ 1 / 16) (hν : ‖ν‖ ≤ 1 / 16) (hβ : ‖β‖ ≤ 1 / 16) :
    Vsh w.h q Y α ν β
      = (1 / (2 * π) : ℂ) * ∫ t : ℝ, PhiT w.h q Y α ν β (((2 : ℝ) : ℂ) + t * I) := by
  have hre : ∀ t : ℝ, (3 / 2 : ℝ) ≤ (((2 : ℝ) : ℂ) + t * I).re := by
    intro t
    simp
    norm_num
  have hsum : LSeriesSummable (fun M => ash α ν β M * ((rmean q M : ℝ) : ℂ)) ((2 : ℝ) : ℂ) :=
    LSeriesSummable_ash_rmean q hα hν hβ (by simp; norm_num)
  have h := tsum_eq_mellin_line w (a := fun M => ash α ν β M * ((rmean q M : ℝ) : ℂ)) (c := 2)
    (by norm_num) hsum hY
  have e1 : Vsh w.h q Y α ν β
      = ∑' M : ℕ, (ash α ν β M * ((rmean q M : ℝ) : ℂ)) * ((Hsym w.h ((M : ℝ) / Y) : ℝ) : ℂ) := by
    unfold Vsh
    refine tsum_congr fun M => ?_
    push_cast
    ring
  rw [e1, h]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  show Ht w.h (((2 : ℝ) : ℂ) + t * I) * (Y : ℂ) ^ (((2 : ℝ) : ℂ) + t * I)
      * LSeries (fun M => ash α ν β M * ((rmean q M : ℝ) : ℂ)) (((2 : ℝ) : ℂ) + t * I)
    = PhiT w.h q Y α ν β (((2 : ℝ) : ℂ) + t * I)
  rw [LSeries_ash_rmean hq hα hν hβ (hre t)]
  unfold PhiT
  ring

theorem differentiableAt_PhiT (hRH : RiemannHypothesis) (w : Weight) (q : ℕ) {Y : ℝ} (hY : 0 < Y)
    {η : ℝ} (hη : 0 < η) {α ν β s : ℂ} (hν : ‖ν‖ ≤ η / 4) (hs : 1 / 2 + η ≤ s.re)
    (h1 : s ≠ 1) (h2 : s + α ≠ 1) (h3 : s + ν + β ≠ 1) (h4 : s + ν ≠ 1) :
    DifferentiableAt ℂ (PhiT w.h q Y α ν β) s := by
  have hνre : -(η / 4) ≤ ν.re := (abs_le.mp ((Complex.abs_re_le_norm ν).trans hν)).1
  have hsν : 1 / 2 < (s + ν).re := by
    rw [Complex.add_re]
    linarith
  have hH : DifferentiableAt ℂ (Ht w.h) s := Ht_differentiableAt w (by linarith)
  have hYc : DifferentiableAt ℂ (fun s : ℂ => (Y : ℂ) ^ s) s :=
    differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast hY.ne'))
  have hZ : DifferentiableAt ℂ (Zsh α ν β) s := differentiableAt_Zsh hRH hsν h1 h2 h3 h4
  have hT : DifferentiableAt ℂ (Thq α ν β q) s := differentiableAt_Thq q (by linarith)
  show DifferentiableAt ℂ (fun s => Ht w.h s * (Y : ℂ) ^ s * Zsh α ν β s * Thq α ν β q s) s
  exact ((hH.fun_mul hYc).fun_mul hZ).fun_mul hT

theorem norm_PhiT_le (hRH : RiemannHypothesis) (w : Weight) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1 / 8) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) (Y : ℝ), 0 < Y → ∀ α ν β s : ℂ, ‖α‖ ≤ η / 4 →
      ‖ν‖ ≤ η / 4 → ‖β‖ ≤ η / 4 → 1 / 2 + η ≤ s.re → s.re ≤ 2 → 3 / 8 ≤ ‖s - 1‖ →
      ‖PhiT w.h q Y α ν β s‖
        ≤ C * 40 ^ q.primeFactors.card * Y ^ s.re * (1 + |s.im|) ^ (-2 : ℝ) := by
  obtain ⟨A, CZ, hA, hCZ, hZ⟩ := norm_Zsh_le hRH hη hη'
  obtain ⟨CH, hH⟩ := Ht_decay w (⌈A⌉₊ + 2)
  refine ⟨max CH 0 * CZ, mul_nonneg (le_max_right _ _) hCZ.le, ?_⟩
  intro q Y hY α ν β s hα hν hβ hs1 hs2 hs3
  have hαre : -(η / 4) ≤ α.re := (abs_le.mp ((Complex.abs_re_le_norm α).trans hα)).1
  have hνre : -(η / 4) ≤ ν.re := (abs_le.mp ((Complex.abs_re_le_norm ν).trans hν)).1
  have hβre : -(η / 4) ≤ β.re := (abs_le.mp ((Complex.abs_re_le_norm β).trans hβ)).1
  have hT : ‖Thq α ν β q s‖ ≤ 40 ^ q.primeFactors.card :=
    norm_Thq_le q (by linarith) (by rw [Complex.add_re]; linarith)
      (by rw [Complex.add_re, Complex.add_re]; linarith) (by rw [Complex.add_re]; linarith)
  have hHs := hH s (by linarith) hs2
  have hZs := hZ α ν β s hα hν hβ hs1 hs2 hs3
  have hYn : ‖(Y : ℂ) ^ s‖ = Y ^ s.re := Complex.norm_cpow_eq_rpow_re_of_pos hY s
  have hx1 : (1 : ℝ) ≤ 1 + |s.im| := le_add_of_nonneg_right (abs_nonneg _)
  have hx0 : (0 : ℝ) < 1 + |s.im| := by linarith
  have hY0 : (0 : ℝ) ≤ Y ^ s.re := Real.rpow_nonneg hY.le _
  have hq0 : (0 : ℝ) ≤ 40 ^ q.primeFactors.card := by positivity
  have hxk : (0 : ℝ) ≤ (1 + |s.im|) ^ (-((⌈A⌉₊ + 2 : ℕ) : ℝ)) := Real.rpow_nonneg hx0.le _
  have hxA : (0 : ℝ) ≤ (1 + |s.im|) ^ A := Real.rpow_nonneg hx0.le _
  have hpow : (1 + |s.im|) ^ (-((⌈A⌉₊ + 2 : ℕ) : ℝ)) * (1 + |s.im|) ^ A
      ≤ (1 + |s.im|) ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hx0]
    apply Real.rpow_le_rpow_of_exponent_le hx1
    have := Nat.le_ceil A
    push_cast
    linarith
  have hHs' : ‖Ht w.h s‖ ≤ max CH 0 * (1 + |s.im|) ^ (-((⌈A⌉₊ + 2 : ℕ) : ℝ)) :=
    hHs.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hxk)
  have hm0 : (0 : ℝ) ≤ max CH 0 := le_max_right _ _
  unfold PhiT
  rw [norm_mul, norm_mul, norm_mul, hYn]
  calc ‖Ht w.h s‖ * Y ^ s.re * ‖Zsh α ν β s‖ * ‖Thq α ν β q s‖
      ≤ (max CH 0 * (1 + |s.im|) ^ (-((⌈A⌉₊ + 2 : ℕ) : ℝ))) * Y ^ s.re
          * (CZ * (1 + |s.im|) ^ A) * 40 ^ q.primeFactors.card := by
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hHs' hY0) hZs
          (norm_nonneg _) (mul_nonneg (mul_nonneg hm0 hxk) hY0)) hT (norm_nonneg _)
          (mul_nonneg (mul_nonneg (mul_nonneg hm0 hxk) hY0) (mul_nonneg hCZ.le hxA))
    _ = max CH 0 * CZ * 40 ^ q.primeFactors.card * Y ^ s.re
          * ((1 + |s.im|) ^ (-((⌈A⌉₊ + 2 : ℕ) : ℝ)) * (1 + |s.im|) ^ A) := by ring
    _ ≤ max CH 0 * CZ * 40 ^ q.primeFactors.card * Y ^ s.re * (1 + |s.im|) ^ (-2 : ℝ) :=
        mul_le_mul_of_nonneg_left hpow
          (mul_nonneg (mul_nonneg (mul_nonneg hm0 hCZ.le) hq0) hY0)

theorem twisted_sum (hRH : RiemannHypothesis) (w : Weight) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 8) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, Squarefree q → ∀ Y : ℝ, 1 ≤ Y → ∀ α ν β : ℂ, ‖α‖ ≤ η / 4 →
      ‖ν‖ ≤ η / 4 → ‖β‖ ≤ η / 4 → ∀ r₀ : ℝ, ‖α‖ < r₀ → ‖ν‖ + ‖β‖ < r₀ → r₀ ≤ 1 / 4 →
      ‖Vsh w.h q Y α ν β - (2 * π * I)⁻¹ * sqInt r₀ (fun ε => PhiT w.h q Y α ν β (1 + ε))‖
        ≤ C * 40 ^ q.primeFactors.card * Y ^ (1 / 2 + η) := by
  obtain ⟨C, hC0, hC⟩ := norm_PhiT_le hRH w hη hη'
  refine ⟨C, hC0, ?_⟩
  intro q hq Y hY α ν β hα hν hβ r₀ hαr hνβr hr₀
  have hY0 : 0 < Y := by linarith
  have hr₀pos : 0 < r₀ := lt_of_le_of_lt (norm_nonneg α) hαr
  have hνr : ‖ν‖ < r₀ := lt_of_le_of_lt (le_add_of_nonneg_right (norm_nonneg β)) hνβr
  have hνβ : ‖ν + β‖ < r₀ := lt_of_le_of_lt (norm_add_le ν β) hνβr
  set S : Set ℂ := {s | s = 1 ∨ s + α = 1 ∨ s + ν + β = 1 ∨ s + ν = 1} with hSdef

  have hpt : ∀ z : ℂ, ‖z‖ < r₀ → ∀ s : ℂ, s + z = 1 → |s.re - 1| < r₀ ∧ |s.im| < r₀ := by
    intro z hz s hs
    have e : s = 1 - z := by rw [← hs]; ring
    constructor
    · have : s.re - 1 = -z.re := by rw [e]; simp
      rw [this, abs_neg]
      exact lt_of_le_of_lt (Complex.abs_re_le_norm z) hz
    · have : s.im = -z.im := by rw [e]; simp
      rw [this, abs_neg]
      exact lt_of_le_of_lt (Complex.abs_im_le_norm z) hz
  have hS : ∀ s ∈ S, |s.re - 1| < r₀ ∧ |s.im| < r₀ := by
    rintro s (h | h | h | h)
    · exact hpt 0 (by simpa using hr₀pos) s (by rw [h, add_zero])
    · exact hpt α hαr s h
    · exact hpt (ν + β) hνβ s (by rw [← h]; ring)
    · exact hpt ν hνr s h
  have hdiff : ∀ s : ℂ, 1 / 2 + η ≤ s.re → s.re ≤ 2 → s ∉ S →
      DifferentiableAt ℂ (PhiT w.h q Y α ν β) s := by
    intro s h1 _ hs
    have hs' : ¬ (s = 1 ∨ s + α = 1 ∨ s + ν + β = 1 ∨ s + ν = 1) := hs
    rw [not_or, not_or, not_or] at hs'
    exact differentiableAt_PhiT hRH w q hY0 hη hν h1 hs'.1 hs'.2.1 hs'.2.2.1 hs'.2.2.2
  have hq0 : (0 : ℝ) ≤ 40 ^ q.primeFactors.card := by positivity
  have hB : ∀ s : ℂ, 1 / 2 + η ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖PhiT w.h q Y α ν β s‖
        ≤ C * 40 ^ q.primeFactors.card * Y ^ (2 : ℝ) * (1 + |s.im|) ^ (-2 : ℝ) := by
    intro s h1 h2 h3
    have h38 : 3 / 8 ≤ ‖s - 1‖ := by
      have h4 : |(s - 1).im| ≤ ‖s - 1‖ := Complex.abs_im_le_norm (s - 1)
      have h5 : (s - 1).im = s.im := by simp
      rw [h5] at h4
      linarith
    refine (hC q Y hY0 α ν β s hα hν hβ h1 h2 h38).trans ?_
    have h6 : Y ^ s.re ≤ Y ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY h2
    have h7 : (0 : ℝ) ≤ (1 + |s.im|) ^ (-2 : ℝ) := Real.rpow_nonneg (by positivity) _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h6 (mul_nonneg hC0 hq0)) h7
  obtain ⟨-, -, hEq⟩ := vertical_sub_vertical_eq_sqInt (Φ := PhiT w.h q Y α ν β)
    (σ₀ := 1 / 2 + η) (c := 2) hr₀pos (by linarith) (by linarith) hS hdiff hB
  have hV := Vsh_eq_line_integral w hq hY0 (α := α) (ν := ν) (β := β) (by linarith) (by linarith)
    (by linarith)
  have hI : (2 * π * I : ℂ)⁻¹ = (1 / (2 * π) : ℂ) * (-I) := by
    rw [mul_inv, Complex.inv_I]
    ring
  have e : Vsh w.h q Y α ν β - (2 * π * I)⁻¹ * sqInt r₀ (fun ε => PhiT w.h q Y α ν β (1 + ε))
      = (1 / (2 * π) : ℂ) * ∫ t : ℝ, PhiT w.h q Y α ν β (((1 / 2 + η : ℝ) : ℂ) + t * I) := by
    rw [hV, hI]
    linear_combination (1 / (2 * π) : ℂ) * hEq
  rw [e]

  have hline : ∀ t : ℝ, ‖PhiT w.h q Y α ν β (((1 / 2 + η : ℝ) : ℂ) + t * I)‖
      ≤ C * 40 ^ q.primeFactors.card * Y ^ (1 / 2 + η) * (1 + |t|) ^ (-2 : ℝ) := by
    intro t
    have hre : ((((1 / 2 + η : ℝ) : ℂ) + t * I)).re = 1 / 2 + η := by simp
    have him : ((((1 / 2 + η : ℝ) : ℂ) + t * I)).im = t := by simp
    have h38 : 3 / 8 ≤ ‖(((1 / 2 + η : ℝ) : ℂ) + t * I) - 1‖ := by
      have h4 := Complex.abs_re_le_norm ((((1 / 2 + η : ℝ) : ℂ) + t * I) - 1)
      have h5 : ((((1 / 2 + η : ℝ) : ℂ) + t * I) - 1).re = η - 1 / 2 := by
        simp
        ring
      rw [h5, abs_of_nonpos (by linarith)] at h4
      linarith
    have h := hC q Y hY0 α ν β (((1 / 2 + η : ℝ) : ℂ) + t * I) hα hν hβ (by rw [hre])
      (by rw [hre]; linarith) h38
    rwa [hre, him] at h
  have hint := norm_integral_le_of_decay hline
  have hK0 : 0 ≤ C * 40 ^ q.primeFactors.card * Y ^ (1 / 2 + η) :=
    mul_nonneg (mul_nonneg hC0 hq0) (Real.rpow_nonneg hY0.le _)
  have hn : ‖(1 / (2 * π) : ℂ)‖ = 1 / (2 * π) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    norm_num
  rw [norm_mul, hn]
  have hπ : (3 : ℝ) < π := Real.pi_gt_three
  calc 1 / (2 * π) * ‖∫ t : ℝ, PhiT w.h q Y α ν β (((1 / 2 + η : ℝ) : ℂ) + t * I)‖
      ≤ 1 / (2 * π) * (2 * (C * 40 ^ q.primeFactors.card * Y ^ (1 / 2 + η))) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = 1 / π * (C * 40 ^ q.primeFactors.card * Y ^ (1 / 2 + η)) := by
        field_simp
    _ ≤ 1 * (C * 40 ^ q.primeFactors.card * Y ^ (1 / 2 + η)) := by
        apply mul_le_mul_of_nonneg_right _ hK0
        rw [div_le_one Real.pi_pos]
        linarith
    _ = C * 40 ^ q.primeFactors.card * Y ^ (1 / 2 + η) := one_mul _

end BHB.MTP
end
end Src_BHB_MainTP_Twisted

section Src_BHB_MainTP_SumK

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

noncomputable section

namespace BHB.MTP

open BHB.MT

namespace SK

theorem mem_Krange_real {θ T : ℝ} {k : ℕ} (hk : k ∈ Krange θ T) :
    1 ≤ k ∧ (k : ℝ) ≤ ymol θ T := by
  unfold Krange at hk
  rw [Finset.mem_Icc] at hk
  refine ⟨hk.1, ?_⟩
  have h2 : (k : ℝ) ≤ (⌊ymol θ T⌋₊ : ℝ) := by exact_mod_cast hk.2
  have h3 : 0 ≤ ymol θ T := by
    by_contra hneg
    have : ⌊ymol θ T⌋₊ = 0 := Nat.floor_of_nonpos (not_le.mp hneg).le
    omega
  exact le_trans h2 (Nat.floor_le h3)

theorem abs_bcoef_le_one {θ T : ℝ} {k : ℕ} (hk : k ∈ Krange θ T) : |bcoef θ T k| ≤ 1 := by
  obtain ⟨hk1, hky⟩ := mem_Krange_real hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hy1 : 1 ≤ ymol θ T := le_trans hk1' hky
  have hy0 : 0 < ymol θ T := by linarith
  have hlogy : 0 ≤ Real.log (ymol θ T) := Real.log_nonneg hy1
  have h1 : 0 ≤ Real.log (ymol θ T / k) :=
    Real.log_nonneg (by rw [le_div_iff₀ hk0]; linarith)
  have h2 : Real.log (ymol θ T / k) ≤ Real.log (ymol θ T) :=
    Real.log_le_log (by positivity) (div_le_self hy0.le hk1')
  have hx0 : 0 ≤ Real.log (ymol θ T / k) / Real.log (ymol θ T) := div_nonneg h1 hlogy
  have hx1 : Real.log (ymol θ T / k) / Real.log (ymol θ T) ≤ 1 := div_le_one_of_le₀ h2 hlogy
  obtain ⟨hP0, hP1⟩ := Ppoly_mem hx0 hx1
  have hmu : |(μ k : ℝ)| ≤ 1 := by
    have := @ArithmeticFunction.abs_moebius_le_one k
    exact_mod_cast this
  unfold bcoef
  rw [abs_mul, abs_of_nonneg hP0]
  calc |(μ k : ℝ)| * Ppoly (Real.log (ymol θ T / k) / Real.log (ymol θ T))
      ≤ 1 * 1 := mul_le_mul hmu hP1 hP0 zero_le_one
    _ = 1 := one_mul 1

theorem sum_Icc_inv_sqrt_le (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, 1 / Real.sqrt k ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h1 : 1 / Real.sqrt ((n + 1 : ℕ) : ℝ)
        ≤ 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) - 2 * Real.sqrt n := by
      have hs : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
      rw [div_le_iff₀ hs]
      have ha : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 = n + 1 := by
        rw [Real.sq_sqrt (by positivity)]; push_cast; ring
      have hb : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt (by positivity)
      nlinarith [sq_nonneg (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ))]
    linarith

theorem sum_Krange_inv_sqrt_le {θ T : ℝ} (hT : 0 ≤ T) :
    ∑ k ∈ Krange θ T, 1 / Real.sqrt k ≤ 2 * Real.sqrt (ymol θ T) := by
  have hy0 : 0 ≤ ymol θ T := Real.rpow_nonneg hT θ
  have h1 : ((⌊ymol θ T⌋₊ : ℕ) : ℝ) ≤ ymol θ T := Nat.floor_le hy0
  have h2 := Real.sqrt_le_sqrt h1
  have h3 := sum_Icc_inv_sqrt_le ⌊ymol θ T⌋₊
  unfold Krange
  linarith

theorem ofReal_cpow_eq {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ((x : ℝ) : ℂ) ^ s = exp ((Real.log x : ℂ) * s) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), Complex.ofReal_log hx.le]

theorem natCast_cpow_eq {k : ℕ} (hk : 1 ≤ k) (s : ℂ) :
    (k : ℂ) ^ s = exp ((Real.log k : ℂ) * s) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have e : (k : ℂ) = ((k : ℝ) : ℂ) := by push_cast; rfl
  rw [e, ofReal_cpow_eq hk0]

theorem one_le_Y {θ T : ℝ} (hθ' : θ ≤ 1 / 2) (hT : 40 ≤ T) {k₁ k₂ : ℕ}
    (hk₁ : k₁ ∈ Krange θ T) (hk₂ : 1 ≤ k₂) : 1 ≤ (k₂ : ℝ) * T / (2 * π * k₁) := by
  obtain ⟨h1, h1y⟩ := mem_Krange_real hk₁
  have hk1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have hk2 : (1 : ℝ) ≤ k₂ := by exact_mod_cast hk₂
  have hT0 : (0 : ℝ) < T := by linarith
  have hs : ymol θ T ≤ Real.sqrt T := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hθ'
  have hπ : 2 * π ≤ Real.sqrt T := by
    rw [Real.le_sqrt (by positivity) hT0.le]
    have h3 : π * π ≤ 3.15 * 3.15 :=
      mul_le_mul Real.pi_lt_d2.le Real.pi_lt_d2.le Real.pi_pos.le (by norm_num)
    have h4 : (2 * π) ^ 2 = 4 * (π * π) := by ring
    rw [h4]
    norm_num at h3
    linarith
  have hss : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT0.le
  rw [le_div_iff₀ (by positivity), one_mul]
  calc 2 * π * k₁ ≤ Real.sqrt T * Real.sqrt T :=
        mul_le_mul hπ (h1y.trans hs) hk1.le (Real.sqrt_nonneg _)
    _ = T := hss
    _ ≤ k₂ * T := by nlinarith

theorem norm_ratio_cpow_le {θ T : ℝ} (hθ' : θ ≤ 1) (hT : 1 < T) {k₁ k₂ : ℕ}
    (hk₁ : k₁ ∈ Krange θ T) (hk₂ : k₂ ∈ Krange θ T) {ww : ℂ} (hww : ‖ww‖ ≤ rhoT T) :
    ‖((k₂ : ℂ) / (k₁ : ℂ)) ^ ww‖ ≤ 3 := by
  obtain ⟨h1, h1y⟩ := mem_Krange_real hk₁
  obtain ⟨h2, h2y⟩ := mem_Krange_real hk₂
  have hk1 : (1 : ℝ) ≤ k₁ := by exact_mod_cast h1
  have hk2 : (1 : ℝ) ≤ k₂ := by exact_mod_cast h2
  have hq : (0 : ℝ) < (k₂ : ℝ) / k₁ := by positivity
  have e1 : ((k₂ : ℂ) / (k₁ : ℂ)) = (((k₂ : ℝ) / k₁ : ℝ) : ℂ) := by push_cast; rfl
  rw [e1, Complex.norm_cpow_eq_rpow_re_of_pos hq, Real.rpow_def_of_pos hq]
  have l1 : 0 ≤ Real.log k₁ := Real.log_nonneg hk1
  have l1' : Real.log k₁ ≤ Real.log (ymol θ T) := Real.log_le_log (by positivity) h1y
  have l2 : 0 ≤ Real.log k₂ := Real.log_nonneg hk2
  have l2' : Real.log k₂ ≤ Real.log (ymol θ T) := Real.log_le_log (by positivity) h2y
  have hlog : |Real.log ((k₂ : ℝ) / k₁)| ≤ Real.log (ymol θ T) := by
    rw [Real.log_div (by positivity) (by positivity), abs_le]
    constructor <;> linarith
  have hre : |ww.re| ≤ rhoT T := (Complex.abs_re_le_norm ww).trans hww
  have hprod : Real.log ((k₂ : ℝ) / k₁) * ww.re ≤ 1 := by
    calc Real.log ((k₂ : ℝ) / k₁) * ww.re ≤ |Real.log ((k₂ : ℝ) / k₁) * ww.re| := le_abs_self _
      _ = |Real.log ((k₂ : ℝ) / k₁)| * |ww.re| := abs_mul _ _
      _ ≤ Real.log (ymol θ T) * rhoT T := mul_le_mul hlog hre (abs_nonneg _) (by linarith)
      _ = θ / 50 := by rw [mul_comm, rhoT_mul_log_ymol hT θ]
      _ ≤ 1 := by linarith
  calc Real.exp (Real.log ((k₂ : ℝ) / k₁) * ww.re) ≤ Real.exp 1 := Real.exp_le_exp.mpr hprod
    _ ≤ 3 := by
        have := Real.exp_one_lt_d9
        norm_num at this
        linarith

theorem continuousOn_PhiT (hRH : RiemannHypothesis) (w : Weight) (q : ℕ) {Y : ℝ} (hY : 0 < Y)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 32) {α ν β : ℂ} (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ)
    (hβ : ‖β‖ ≤ ρ) :
    ContinuousOn (fun ε => PhiT w.h q Y α ν β (1 + ε)) (sqBdy (4 * ρ)) := by
  intro ε hε
  have h4 : 4 * ρ ≤ ‖ε‖ := norm_ge_of_mem_sqBdy hε
  have h6 : ‖ε‖ ≤ 3 / 2 * (4 * ρ) := norm_le_of_mem_sqBdy hε
  have hne : ∀ z : ℂ, ‖z‖ < 4 * ρ → ε + z ≠ 0 := by
    intro z hz h0
    have e : ε = -z := by linear_combination h0
    rw [e, norm_neg] at h4
    linarith
  have hre : 1 / 2 + 1 / 8 ≤ (1 + ε).re := by
    have h7 : -ε.re ≤ ‖ε‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm ε)
    rw [Complex.add_re, Complex.one_re]
    linarith
  have hνβ : ‖ν + β‖ < 4 * ρ := lt_of_le_of_lt (norm_add_le ν β) (by linarith)
  have h1 : (1 : ℂ) + ε ≠ 1 := by
    intro h0
    exact hne 0 (by simpa using hρ) (by linear_combination h0)
  have h2 : (1 : ℂ) + ε + α ≠ 1 := by
    intro h0
    exact hne α (by linarith) (by linear_combination h0)
  have h3 : (1 : ℂ) + ε + ν + β ≠ 1 := by
    intro h0
    exact hne (ν + β) hνβ (by linear_combination h0)
  have h4' : (1 : ℂ) + ε + ν ≠ 1 := by
    intro h0
    exact hne ν (by linarith) (by linear_combination h0)
  have hd := differentiableAt_PhiT hRH w q hY (η := 1 / 8) (by norm_num) (α := α) (ν := ν)
    (β := β) (s := 1 + ε) (by linarith) hre h1 h2 h3 h4'
  have hc : ContinuousAt (fun ε : ℂ => PhiT w.h q Y α ν β (1 + ε)) ε :=
    ContinuousAt.comp (f := fun ε : ℂ => 1 + ε) (g := PhiT w.h q Y α ν β) hd.continuousAt
      (by fun_prop)
  exact hc.continuousWithinAt

end SK

theorem innerSeries_eq_Vsh (h : ℝ → ℝ) {T : ℝ} (hT : 0 < T) {k₁ k₂ : ℕ} (h1 : 1 ≤ k₁)
    (h2 : Squarefree k₂) (α ν β : ℂ) :
    ∑' M : ℕ, ash α ν β M *
        ((rmean k₂ (M * k₁) * Hsym h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ)
      = Vsh h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β := by
  unfold Vsh
  refine tsum_congr fun M => ?_
  have hk1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have hk2 : (0 : ℝ) < k₂ := by exact_mod_cast Nat.pos_of_ne_zero h2.ne_zero
  have e : 2 * π * ((M : ℝ) * k₁ / k₂) / T = (M : ℝ) / ((k₂ : ℝ) * T / (2 * π * k₁)) := by
    field_simp
  rw [rmean_mul_right h2 M, e]

theorem cpow_identity {T : ℝ} (hT : 0 < T) {k₁ k₂ : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂) (ε w : ℂ) :
    (1 / (k₂ : ℂ)) * ((k₂ : ℂ) / (k₁ : ℂ)) ^ w
        * (((k₂ : ℝ) * T / (2 * π * k₁) : ℝ) : ℂ) ^ (1 + ε)
      = ((T / (2 * π) : ℝ) : ℂ) * ((T / (2 * π) : ℝ) : ℂ) ^ ε
          * ((k₁ : ℂ) ^ (-1 - (ε + w)) * (k₂ : ℂ) ^ (ε + w)) := by
  have hk1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have hk2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have hX : (0 : ℝ) < T / (2 * π) := by positivity
  have hY : (0 : ℝ) < (k₂ : ℝ) * T / (2 * π * k₁) := by positivity
  have hq : (0 : ℝ) < (k₂ : ℝ) / k₁ := by positivity
  have l1 : Real.log ((k₂ : ℝ) / k₁) = Real.log k₂ - Real.log k₁ :=
    Real.log_div hk2.ne' hk1.ne'
  have l2 : Real.log ((k₂ : ℝ) * T / (2 * π * k₁))
      = Real.log k₂ + Real.log (T / (2 * π)) - Real.log k₁ := by
    have e : (k₂ : ℝ) * T / (2 * π * k₁) = k₂ * (T / (2 * π)) / k₁ := by field_simp
    rw [e, Real.log_div (by positivity) hk1.ne', Real.log_mul hk2.ne' hX.ne']
  have f1 : (1 / (k₂ : ℂ)) = exp (-(Real.log k₂ : ℂ)) := by
    rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hk2]
    simp
  have f2 : ((k₂ : ℂ) / (k₁ : ℂ)) ^ w
      = exp (((Real.log k₂ : ℂ) - (Real.log k₁ : ℂ)) * w) := by
    have e1 : ((k₂ : ℂ) / (k₁ : ℂ)) = (((k₂ : ℝ) / k₁ : ℝ) : ℂ) := by push_cast; rfl
    rw [e1, SK.ofReal_cpow_eq hq, l1]
    push_cast
    rfl
  have f3 : (((k₂ : ℝ) * T / (2 * π * k₁) : ℝ) : ℂ) ^ (1 + ε)
      = exp (((Real.log k₂ : ℂ) + (Real.log (T / (2 * π)) : ℂ) - (Real.log k₁ : ℂ))
          * (1 + ε)) := by
    rw [SK.ofReal_cpow_eq hY, l2]
    push_cast
    rfl
  have f4 : ((T / (2 * π) : ℝ) : ℂ) = exp ((Real.log (T / (2 * π)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hX]
  have f5 : ((T / (2 * π) : ℝ) : ℂ) ^ ε = exp ((Real.log (T / (2 * π)) : ℂ) * ε) :=
    SK.ofReal_cpow_eq hX ε
  rw [f1, f2, f3, f5, SK.natCast_cpow_eq h1, SK.natCast_cpow_eq h2]
  conv_rhs => rw [f4]
  simp only [← Complex.exp_add]
  congr 1
  ring

namespace SK

def Gk (h : ℝ → ℝ) (θ T : ℝ) (α ν β ww : ℂ) (k₁ k₂ : ℕ) (ε : ℂ) : ℂ :=
  ((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ) * (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww *
    PhiT h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε))

theorem sqInt_Gk (h : ℝ → ℝ) (θ T : ℝ) (α ν β ww : ℂ) (k₁ k₂ : ℕ) (r : ℝ) :
    ((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ) *
        (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww * ((2 * π * I)⁻¹ * sqInt r (fun ε =>
          PhiT h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε))))
      = (2 * π * I)⁻¹ * sqInt r (Gk h θ T α ν β ww k₁ k₂) := by
  have e1 := sqInt_const_mul r ((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ)
    (fun ε => ((k₂ : ℂ) / (k₁ : ℂ)) ^ ww *
      PhiT h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε))
  have e2 := sqInt_const_mul r (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww)
    (fun ε => PhiT h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε))
  have e3 : sqInt r (Gk h θ T α ν β ww k₁ k₂)
      = ((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ) * (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww *
        sqInt r (fun ε =>
          PhiT h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε))) := by
    rw [← e2]
    exact e1
  rw [e3]
  ring

theorem continuousOn_Gk (hRH : RiemannHypothesis) (w : Weight) {θ T : ℝ} (hT : 0 < T)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 32) {α ν β : ℂ} (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ)
    (hβ : ‖β‖ ≤ ρ) (ww : ℂ) {k₁ k₂ : ℕ} (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂) :
    ContinuousOn (Gk w.h θ T α ν β ww k₁ k₂) (sqBdy (4 * ρ)) := by
  have hk1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have hk2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have hY : (0 : ℝ) < (k₂ : ℝ) * T / (2 * π * k₁) := by positivity
  exact continuousOn_const.mul
    (continuousOn_const.mul (continuousOn_PhiT hRH w _ hY hρ hρ' hα hν hβ))

theorem sum_Gk (h : ℝ → ℝ) (θ : ℝ) {T : ℝ} (hT : 0 < T) (α ν β ww ε : ℂ) :
    ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, Gk h θ T α ν β ww k₁ k₂ ε
      = ((T / (2 * π) : ℝ) : ℂ) * (Ht h (1 + ε) * ((T / (2 * π) : ℝ) : ℂ) ^ ε
          * Zsh α ν β (1 + ε) * SS (ymol θ T) ε α ν β ww) := by
  unfold SS
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
  refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
  have h1 := (mem_Krange_real hk₁).1
  have h2 := (mem_Krange_real hk₂).1
  have hid := cpow_identity hT h1 h2 ε ww
  have hb : ((μ k₁ : ℝ) * Pm (ymol θ T) k₁ * ((μ k₂ : ℝ) * Pm (ymol θ T) k₂) : ℝ)
      = bcoef θ T k₁ * bcoef θ T k₂ := rfl
  have hc : ((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ)
      = ((bcoef θ T k₁ * bcoef θ T k₂ : ℝ) : ℂ) * (1 / (k₂ : ℂ)) := by
    push_cast
    ring
  unfold Gk PhiT
  rw [hb, hc]
  linear_combination (((bcoef θ T k₁ * bcoef θ T k₂ : ℝ) : ℂ) * Ht h (1 + ε)
    * Zsh α ν β (1 + ε) * Thq α ν β (k₂ / Nat.gcd k₁ k₂) (1 + ε)) * hid

end SK

theorem sum_sqInt_eq_JJ (hRH : RiemannHypothesis) (w : Weight) {θ : ℝ} (hθ : 0 < θ)
    (hθ' : θ < 1 / 2) : ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ α ν β ww : ℂ, ‖α‖ ≤ rhoT T → ‖ν‖ ≤ rhoT T →
      ‖β‖ ≤ rhoT T → ‖ww‖ ≤ rhoT T →
      ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, ((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ) *
          (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww * ((2 * π * I)⁻¹ * sqInt (4 * rhoT T) (fun ε =>
            PhiT w.h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε))))
        = ((T / (2 * π) : ℝ) : ℂ) * JJ w.h θ T α ν β ww := by
  refine ⟨3, ?_⟩
  intro T hT α ν β ww hα hν hβ _
  have hT1 : 1 < T := by linarith
  have hT0 : 0 < T := by linarith
  have hρ : 0 < rhoT T := rhoT_pos hT1
  have hρ32 : rhoT T ≤ 1 / 32 := by
    have hL : 1 ≤ Real.log T := by
      rw [Real.le_log_iff_exp_le hT0]
      have := Real.exp_one_lt_d9
      norm_num at this
      linarith
    unfold rhoT
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hr : (0 : ℝ) ≤ 4 * rhoT T := by positivity
  have hGc : ∀ k₁ ∈ Krange θ T, ∀ k₂ ∈ Krange θ T,
      ContinuousOn (SK.Gk w.h θ T α ν β ww k₁ k₂) (sqBdy (4 * rhoT T)) := fun k₁ hk₁ k₂ hk₂ =>
    SK.continuousOn_Gk hRH w hT0 hρ hρ32 hα hν hβ ww (SK.mem_Krange_real hk₁).1
      (SK.mem_Krange_real hk₂).1
  have hGc1 : ∀ k₁ ∈ Krange θ T, ContinuousOn
      (fun ε => ∑ k₂ ∈ Krange θ T, SK.Gk w.h θ T α ν β ww k₁ k₂ ε) (sqBdy (4 * rhoT T)) :=
    fun k₁ hk₁ => continuousOn_finsetSum _ (hGc k₁ hk₁)
  have hs1 : sqInt (4 * rhoT T)
        (fun ε => ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, SK.Gk w.h θ T α ν β ww k₁ k₂ ε)
      = ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, sqInt (4 * rhoT T) (SK.Gk w.h θ T α ν β ww k₁ k₂) := by
    have a1 := sqInt_finset_sum hr (Krange θ T)
      (f := fun k₁ ε => ∑ k₂ ∈ Krange θ T, SK.Gk w.h θ T α ν β ww k₁ k₂ ε) hGc1
    refine a1.trans (Finset.sum_congr rfl fun k₁ hk₁ => ?_)
    exact sqInt_finset_sum hr (Krange θ T) (f := fun k₂ => SK.Gk w.h θ T α ν β ww k₁ k₂)
      (hGc k₁ hk₁)
  have hs2 : sqInt (4 * rhoT T)
        (fun ε => ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, SK.Gk w.h θ T α ν β ww k₁ k₂ ε)
      = ((T / (2 * π) : ℝ) : ℂ) * sqInt (4 * rhoT T) (fun ε => Ht w.h (1 + ε)
          * ((T / (2 * π) : ℝ) : ℂ) ^ ε * Zsh α ν β (1 + ε) * SS (ymol θ T) ε α ν β ww) := by
    rw [← sqInt_const_mul]
    congr 1
    funext ε
    exact SK.sum_Gk w.h θ hT0 α ν β ww ε
  calc ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, ((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ) *
          (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww * ((2 * π * I)⁻¹ * sqInt (4 * rhoT T) (fun ε =>
            PhiT w.h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε))))
      = ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
          (2 * π * I)⁻¹ * sqInt (4 * rhoT T) (SK.Gk w.h θ T α ν β ww k₁ k₂) :=
        Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ =>
          SK.sqInt_Gk w.h θ T α ν β ww k₁ k₂ (4 * rhoT T)
    _ = (2 * π * I)⁻¹ * ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
          sqInt (4 * rhoT T) (SK.Gk w.h θ T α ν β ww k₁ k₂) := by
        simp only [Finset.mul_sum]
    _ = ((T / (2 * π) : ℝ) : ℂ) * JJ w.h θ T α ν β ww := by
        rw [← hs1, hs2]
        unfold JJ
        ring

theorem sum_error_le (K : ℝ) {θ η : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1) (hη : 0 < η) :
    ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T →
    ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, (1 / (k₂ : ℝ))
        * K ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card
        * ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η)
      ≤ C * T ^ (1 / 2 + θ + 3 * η) := by
  obtain ⟨C, hC⟩ := pow_omega_le K hη
  have hC1 : 1 ≤ C := by
    have := hC 1 le_rfl
    simpa using this
  have hC0 : 0 < C := by linarith
  refine ⟨4 * C, ?_⟩
  intro T hT
  have hT0 : 0 < T := by linarith
  have hy1 : 1 ≤ ymol θ T := Real.one_le_rpow hT hθ.le
  have hy0 : 0 < ymol θ T := by linarith
  have hterm : ∀ k₁ ∈ Krange θ T, ∀ k₂ ∈ Krange θ T,
      (1 / (k₂ : ℝ)) * K ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card
        * ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η)
      ≤ C * T ^ (1 / 2 + η) * ymol θ T ^ (2 * η)
          * (1 / Real.sqrt k₁ * (1 / Real.sqrt k₂)) := by
    intro k₁ hk₁ k₂ hk₂
    obtain ⟨h1, h1y⟩ := SK.mem_Krange_real hk₁
    obtain ⟨h2, h2y⟩ := SK.mem_Krange_real hk₂
    have hk1 : (1 : ℝ) ≤ k₁ := by exact_mod_cast h1
    have hk2 : (1 : ℝ) ≤ k₂ := by exact_mod_cast h2
    have hk1p : (0 : ℝ) < k₁ := by linarith
    have hk2p : (0 : ℝ) < k₂ := by linarith
    have hs1 : 0 < Real.sqrt k₁ := Real.sqrt_pos.mpr hk1p
    have hs2 : 0 < Real.sqrt k₂ := Real.sqrt_pos.mpr hk2p
    have hg : Nat.gcd k₁ k₂ ∣ k₂ := Nat.gcd_dvd_right _ _
    have hgpos : 0 < Nat.gcd k₁ k₂ := Nat.gcd_pos_of_pos_right _ h2
    have hq1 : 1 ≤ k₂ / Nat.gcd k₁ k₂ := Nat.div_pos (Nat.le_of_dvd h2 hg) hgpos
    have hqle : ((k₂ / Nat.gcd k₁ k₂ : ℕ) : ℝ) ≤ k₂ := by
      exact_mod_cast Nat.div_le_self _ _
    have hKb : K ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card ≤ C * (k₂ : ℝ) ^ η :=
      (hC _ hq1).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hqle hη.le) hC0.le)
    have hYb : ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η)
        ≤ (k₂ : ℝ) ^ (1 / 2 + η) * T ^ (1 / 2 + η) * (1 / Real.sqrt k₁) := by
      have hπ : (1 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
      have a1 : (k₂ : ℝ) * T / (2 * π * k₁) ≤ (k₂ : ℝ) * T / k₁ := by
        apply div_le_div_of_nonneg_left (by positivity) hk1p
        nlinarith
      have a2 : ((k₂ : ℝ) * T / k₁) ^ (1 / 2 + η)
          = (k₂ : ℝ) ^ (1 / 2 + η) * T ^ (1 / 2 + η) / (k₁ : ℝ) ^ (1 / 2 + η) := by
        rw [Real.div_rpow (by positivity) hk1p.le, Real.mul_rpow hk2p.le hT0.le]
      have a3 : Real.sqrt k₁ ≤ (k₁ : ℝ) ^ (1 / 2 + η) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
      calc ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η)
          ≤ ((k₂ : ℝ) * T / k₁) ^ (1 / 2 + η) :=
            Real.rpow_le_rpow (by positivity) a1 (by positivity)
        _ = (k₂ : ℝ) ^ (1 / 2 + η) * T ^ (1 / 2 + η) / (k₁ : ℝ) ^ (1 / 2 + η) := a2
        _ ≤ (k₂ : ℝ) ^ (1 / 2 + η) * T ^ (1 / 2 + η) / Real.sqrt k₁ :=
            div_le_div_of_nonneg_left (by positivity) hs1 a3
        _ = (k₂ : ℝ) ^ (1 / 2 + η) * T ^ (1 / 2 + η) * (1 / Real.sqrt k₁) := by
            rw [mul_one_div]
    have he : (1 / (k₂ : ℝ)) * ((k₂ : ℝ) ^ η * (k₂ : ℝ) ^ (1 / 2 + η))
        = (k₂ : ℝ) ^ (2 * η) * (1 / Real.sqrt k₂) := by
      have hss : Real.sqrt k₂ * Real.sqrt k₂ = k₂ := Real.mul_self_sqrt hk2p.le
      have e0 : (k₂ : ℝ) ^ η * (k₂ : ℝ) ^ (1 / 2 + η) = (k₂ : ℝ) ^ (2 * η) * Real.sqrt k₂ := by
        rw [← Real.rpow_add hk2p, Real.sqrt_eq_rpow, ← Real.rpow_add hk2p]
        congr 1
        ring
      rw [e0]
      field_simp
      nlinarith
    have hk2η : (k₂ : ℝ) ^ (2 * η) ≤ ymol θ T ^ (2 * η) :=
      Real.rpow_le_rpow hk2p.le h2y (by positivity)
    calc (1 / (k₂ : ℝ)) * K ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card
          * ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η)
        ≤ (1 / (k₂ : ℝ)) * (C * (k₂ : ℝ) ^ η)
            * ((k₂ : ℝ) ^ (1 / 2 + η) * T ^ (1 / 2 + η) * (1 / Real.sqrt k₁)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hKb (by positivity)) hYb (by positivity)
            (by positivity)
      _ = C * T ^ (1 / 2 + η) * ((1 / (k₂ : ℝ)) * ((k₂ : ℝ) ^ η * (k₂ : ℝ) ^ (1 / 2 + η)))
            * (1 / Real.sqrt k₁) := by ring
      _ = C * T ^ (1 / 2 + η) * ((k₂ : ℝ) ^ (2 * η) * (1 / Real.sqrt k₂))
            * (1 / Real.sqrt k₁) := by rw [he]
      _ ≤ C * T ^ (1 / 2 + η) * (ymol θ T ^ (2 * η) * (1 / Real.sqrt k₂))
            * (1 / Real.sqrt k₁) := by gcongr
      _ = C * T ^ (1 / 2 + η) * ymol θ T ^ (2 * η)
            * (1 / Real.sqrt k₁ * (1 / Real.sqrt k₂)) := by ring
  have hS := SK.sum_Krange_inv_sqrt_le (θ := θ) hT0.le
  have hS0 : 0 ≤ ∑ k ∈ Krange θ T, 1 / Real.sqrt k :=
    Finset.sum_nonneg fun k _ => by positivity
  have hyy : Real.sqrt (ymol θ T) * Real.sqrt (ymol θ T) = ymol θ T := Real.mul_self_sqrt hy0.le
  have hpow : T ^ (1 / 2 + η) * ymol θ T ^ (2 * η) * ymol θ T ≤ T ^ (1 / 2 + θ + 3 * η) := by
    unfold ymol
    rw [← Real.rpow_mul hT0.le, ← Real.rpow_add hT0, ← Real.rpow_add hT0]
    apply Real.rpow_le_rpow_of_exponent_le hT
    nlinarith [mul_le_mul_of_nonneg_right hθ' hη.le]
  calc ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, (1 / (k₂ : ℝ))
          * K ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card
          * ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η)
      ≤ ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, C * T ^ (1 / 2 + η) * ymol θ T ^ (2 * η)
          * (1 / Real.sqrt k₁ * (1 / Real.sqrt k₂)) :=
        Finset.sum_le_sum fun k₁ hk₁ => Finset.sum_le_sum fun k₂ hk₂ => hterm k₁ hk₁ k₂ hk₂
    _ = C * T ^ (1 / 2 + η) * ymol θ T ^ (2 * η)
          * ((∑ k ∈ Krange θ T, 1 / Real.sqrt k) * (∑ k ∈ Krange θ T, 1 / Real.sqrt k)) := by
        rw [Finset.sum_mul_sum]
        simp only [Finset.mul_sum]
    _ ≤ C * T ^ (1 / 2 + η) * ymol θ T ^ (2 * η)
          * ((2 * Real.sqrt (ymol θ T)) * (2 * Real.sqrt (ymol θ T))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hS hS hS0 (by positivity)) (by positivity)
    _ = 4 * C * (T ^ (1 / 2 + η) * ymol θ T ^ (2 * η) * ymol θ T) := by
        linear_combination (4 * C * T ^ (1 / 2 + η) * ymol θ T ^ (2 * η)) * hyy
    _ ≤ 4 * C * T ^ (1 / 2 + θ + 3 * η) := mul_le_mul_of_nonneg_left hpow (by positivity)

theorem MainPsh_approx (hRH : RiemannHypothesis) (w : Weight) {θ : ℝ} (hθ : 0 < θ)
    (hθ' : θ < 1 / 2) : ∃ C η T₀ : ℝ, 0 < η ∧ ∀ T ≥ T₀, ∀ α ν β ww : ℂ, ‖α‖ ≤ rhoT T →
      ‖ν‖ ≤ rhoT T → ‖β‖ ≤ rhoT T → ‖ww‖ ≤ rhoT T →
      ‖MainPsh w.h θ T α ν β ww - (-2) * (((T / (2 * π) : ℝ) : ℂ) * JJ w.h θ T α ν β ww)‖
        ≤ C * T ^ (1 - η) := by
  have hη0 : 0 < min (1 / 8 : ℝ) ((1 / 2 - θ) / 4) := lt_min (by norm_num) (by linarith)
  have hη8 : min (1 / 8 : ℝ) ((1 / 2 - θ) / 4) ≤ 1 / 8 := min_le_left _ _
  have hηθ : min (1 / 8 : ℝ) ((1 / 2 - θ) / 4) ≤ (1 / 2 - θ) / 4 := min_le_right _ _
  generalize min (1 / 8 : ℝ) ((1 / 2 - θ) / 4) = η at hη0 hη8 hηθ
  obtain ⟨C₁, hC₁, htw⟩ := twisted_sum hRH w hη0 hη8
  obtain ⟨C₂, hC₂⟩ := sum_error_le 40 hθ (by linarith) hη0
  obtain ⟨T₁, hJJ⟩ := sum_sqInt_eq_JJ hRH w hθ hθ'
  refine ⟨2 * (3 * C₁ * max C₂ 0), η, max (max T₁ 40) (Real.exp (2 / (25 * η))), hη0, ?_⟩
  intro T hT α ν β ww hα hν hβ hww
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT40 : (40 : ℝ) ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hTe : Real.exp (2 / (25 * η)) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hTone : 1 < T := by linarith
  have hL : 2 / (25 * η) ≤ Real.log T := (Real.le_log_iff_exp_le hT0).mpr hTe
  have hLpos : 0 < Real.log T := Real.log_pos hTone
  have hρ : 0 < rhoT T := rhoT_pos hTone
  have hρη : rhoT T ≤ η / 4 := by
    unfold rhoT
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hL
    nlinarith

  have hD : MainPsh w.h θ T α ν β ww - (-2) * (((T / (2 * π) : ℝ) : ℂ) * JJ w.h θ T α ν β ww)
      = (-2) * ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
          ((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ) * (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww *
            ((∑' M : ℕ, ash α ν β M *
                ((rmean k₂ (M * k₁) * Hsym w.h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ))
              - (2 * π * I)⁻¹ * sqInt (4 * rhoT T) (fun ε =>
                PhiT w.h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε)))) := by
    rw [← hJJ T hT1 α ν β ww hα hν hβ hww]
    unfold MainPsh
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    ring

  have hterm : ∀ k₁ ∈ Krange θ T, ∀ k₂ ∈ Krange θ T,
      ‖((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ) * (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww *
          ((∑' M : ℕ, ash α ν β M *
              ((rmean k₂ (M * k₁) * Hsym w.h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ))
            - (2 * π * I)⁻¹ * sqInt (4 * rhoT T) (fun ε =>
              PhiT w.h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε))))‖
        ≤ 3 * C₁ * ((1 / (k₂ : ℝ)) * 40 ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card
            * ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η)) := by
    intro k₁ hk₁ k₂ hk₂
    obtain ⟨h1, -⟩ := SK.mem_Krange_real hk₁
    obtain ⟨h2, -⟩ := SK.mem_Krange_real hk₂
    have hk1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
    have hk2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
    have hY1 : 1 ≤ (k₂ : ℝ) * T / (2 * π * k₁) := SK.one_le_Y hθ'.le hT40 hk₁ h2
    have hRHS : 0 ≤ 3 * C₁ * ((1 / (k₂ : ℝ)) * 40 ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card
        * ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η)) := by positivity
    by_cases hsq : Squarefree k₂
    · rw [innerSeries_eq_Vsh w.h hT0 h1 hsq α ν β]
      have hq : Squarefree (k₂ / Nat.gcd k₁ k₂) :=
        hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
      have hV := htw _ hq _ hY1 α ν β (hα.trans hρη) (hν.trans hρη) (hβ.trans hρη)
        (4 * rhoT T) (by linarith) (by linarith) (by linarith)
      have hc : ‖((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ)‖ ≤ 1 / (k₂ : ℝ) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hk2]
        apply div_le_div_of_nonneg_right _ hk2.le
        calc |bcoef θ T k₁| * |bcoef θ T k₂| ≤ 1 * 1 :=
              mul_le_mul (SK.abs_bcoef_le_one hk₁) (SK.abs_bcoef_le_one hk₂) (abs_nonneg _)
                zero_le_one
          _ = 1 := one_mul 1
      have hpw := SK.norm_ratio_cpow_le (by linarith : θ ≤ 1) hTone hk₁ hk₂ hww
      rw [norm_mul, norm_mul]
      calc ‖((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ)‖ * (‖((k₂ : ℂ) / (k₁ : ℂ)) ^ ww‖
            * ‖Vsh w.h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β
              - (2 * π * I)⁻¹ * sqInt (4 * rhoT T) (fun ε =>
                PhiT w.h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε))‖)
          ≤ (1 / (k₂ : ℝ)) * (3 * (C₁ * 40 ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card
              * ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η))) :=
            mul_le_mul hc (mul_le_mul hpw hV (norm_nonneg _) (by norm_num))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
        _ = 3 * C₁ * ((1 / (k₂ : ℝ)) * 40 ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card
              * ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η)) := by ring
    · have hb : bcoef θ T k₂ = 0 := by
        unfold bcoef
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
        simp
      rw [hb]
      simpa using hRHS
  have hS := hC₂ T hTone.le
  have hpow : T ^ (1 / 2 + θ + 3 * η) ≤ T ^ (1 - η) :=
    Real.rpow_le_rpow_of_exponent_le hTone.le (by linarith)
  have hS' : ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, (1 / (k₂ : ℝ))
        * 40 ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card
        * ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η) ≤ max C₂ 0 * T ^ (1 - η) :=
    calc _ ≤ C₂ * T ^ (1 / 2 + θ + 3 * η) := hS
      _ ≤ max C₂ 0 * T ^ (1 / 2 + θ + 3 * η) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C₂ 0 * T ^ (1 - η) := mul_le_mul_of_nonneg_left hpow (le_max_right _ _)
  rw [hD, norm_mul]
  have h2 : ‖(-2 : ℂ)‖ = 2 := by norm_num
  rw [h2]
  calc 2 * ‖∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
          ((bcoef θ T k₁ * bcoef θ T k₂ / k₂ : ℝ) : ℂ) * (((k₂ : ℂ) / (k₁ : ℂ)) ^ ww *
            ((∑' M : ℕ, ash α ν β M *
                ((rmean k₂ (M * k₁) * Hsym w.h (2 * π * ((M : ℝ) * k₁ / k₂) / T) : ℝ) : ℂ))
              - (2 * π * I)⁻¹ * sqInt (4 * rhoT T) (fun ε =>
                PhiT w.h (k₂ / Nat.gcd k₁ k₂) ((k₂ : ℝ) * T / (2 * π * k₁)) α ν β (1 + ε))))‖
      ≤ 2 * ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
          3 * C₁ * ((1 / (k₂ : ℝ)) * 40 ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card
            * ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₁ hk₁ => ?_)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₂ hk₂ => hterm k₁ hk₁ k₂ hk₂)
    _ = 2 * (3 * C₁ * ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T, (1 / (k₂ : ℝ))
          * 40 ^ (k₂ / Nat.gcd k₁ k₂).primeFactors.card
          * ((k₂ : ℝ) * T / (2 * π * k₁)) ^ (1 / 2 + η)) := by
        simp only [Finset.mul_sum]
    _ ≤ 2 * (3 * C₁ * (max C₂ 0 * T ^ (1 - η))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS' (by positivity)) (by norm_num)
    _ = 2 * (3 * C₁ * max C₂ 0) * T ^ (1 - η) := by ring

end BHB.MTP
end
end Src_BHB_MainTP_SumK

section Src_BHB_MainTP_Diag

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

noncomputable section

namespace BHB.MTP

def u2 (ε α ν β w : ℂ) (q : ℕ) : ℂ := ∏ p ∈ q.primeFactors, taup ε α ν β w p / (p : ℂ)

namespace DG

theorem cpow_eq_prod {m : ℕ} (hm : Squarefree m) (s : ℂ) :
    (m : ℂ) ^ s = ∏ p ∈ m.primeFactors, (p : ℂ) ^ s := by
  have key : ∀ t : Finset ℕ, (((∏ p ∈ t, p : ℕ) : ℕ) : ℂ) ^ s = ∏ p ∈ t, (p : ℂ) ^ s := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul,
        Complex.natCast_mul_natCast_cpow, ih]
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hm]
  exact key _

theorem sum_divisors_prod_mul_prod {g : ℕ} (hg : Squarefree g) (F H : ℕ → ℂ) :
    ∑ n ∈ g.divisors, (∏ p ∈ n.primeFactors, F p) * ∏ p ∈ (g / n).primeFactors, H p
      = ∏ p ∈ g.primeFactors, (F p + H p) := by
  have hm := (ArithmeticFunction.IsMultiplicative.prodPrimeFactors F).mul
    (ArithmeticFunction.IsMultiplicative.prodPrimeFactors H)
  have h1 : (ArithmeticFunction.prodPrimeFactors F * ArithmeticFunction.prodPrimeFactors H) g
      = ∑ n ∈ g.divisors, (∏ p ∈ n.primeFactors, F p) * ∏ p ∈ (g / n).primeFactors, H p := by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
      (f := fun a b => ArithmeticFunction.prodPrimeFactors F a
        * ArithmeticFunction.prodPrimeFactors H b)]
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨⟨m, hm⟩, hg0⟩ := Nat.mem_divisors.mp hn
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at hm
      exact hg0 hm
    have hgn : g / n = m := by
      rw [hm]
      exact Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hn0)
    have hm0 : m ≠ 0 := by
      rintro rfl
      simp at hm
      exact hg0 hm
    rw [hgn, ArithmeticFunction.prodPrimeFactors_apply hn0,
      ArithmeticFunction.prodPrimeFactors_apply hm0]
  have h2 : (ArithmeticFunction.prodPrimeFactors F * ArithmeticFunction.prodPrimeFactors H) g
      = ∏ p ∈ g.primeFactors,
          (ArithmeticFunction.prodPrimeFactors F * ArithmeticFunction.prodPrimeFactors H) p := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hg]
    exact hm.map_prod_of_prime _ fun p hp => Nat.prime_of_mem_primeFactors hp
  rw [← h1, h2]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp1 : ∀ K : ℕ → ℂ, ArithmeticFunction.prodPrimeFactors K p = K p := by
    intro K
    rw [ArithmeticFunction.prodPrimeFactors_apply hpp.ne_zero, hpp.primeFactors,
      Finset.prod_singleton]
  have h11 : ∀ K : ℕ → ℂ, ArithmeticFunction.prodPrimeFactors K 1 = 1 := by
    intro K
    rw [ArithmeticFunction.prodPrimeFactors_apply one_ne_zero, Nat.primeFactors_one,
      Finset.prod_empty]
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
      (f := fun a b => ArithmeticFunction.prodPrimeFactors F a
        * ArithmeticFunction.prodPrimeFactors H b),
    hpp.sum_divisors, Nat.div_self hpp.pos, Nat.div_one, hp1, hp1, h11, h11]
  ring

theorem u2_mul {m q : ℕ} (h : Nat.Coprime m q) (ε α ν β w : ℂ) :
    u2 ε α ν β w (m * q) = u2 ε α ν β w m * u2 ε α ν β w q := by
  unfold u2
  rw [Nat.Coprime.primeFactors_mul h, Finset.prod_union h.disjoint_primeFactors]

theorem u2_eq_div {q : ℕ} (hq : Squarefree q) (ε α ν β w : ℂ) :
    u2 ε α ν β w q = (∏ p ∈ q.primeFactors, taup ε α ν β w p) / (q : ℂ) := by
  unfold u2
  rw [Finset.prod_div_distrib, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hq]

end DG

theorem cpow_mul_Thq_eq_u2 {q : ℕ} (hq : Squarefree q) (ε α ν β w : ℂ) :
    (q : ℂ) ^ (ε + w) * Thq α ν β q (1 + ε) = u2 ε α ν β w q := by
  rw [DG.cpow_eq_prod hq, Thq, u2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  unfold taup
  rw [Complex.cpow_add 1 (ε + w) hp0, Complex.cpow_one]
  field_simp

theorem psi_add_prime {p : ℕ} (hp : p.Prime) (ε α ν β w : ℂ) :
    (1 - thp α ν β p (1 + ε)) / (p : ℂ)
        + (p : ℂ) ^ (-1 - (ε + w)) * (taup ε α ν β w p / (p : ℂ))
      = 1 / (p : ℂ) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h : (p : ℂ) ^ (-1 - (ε + w)) * (p : ℂ) ^ (1 + (ε + w)) = 1 := by
    rw [← Complex.cpow_add _ _ hp0, show -1 - (ε + w) + (1 + (ε + w)) = 0 by ring,
      Complex.cpow_zero]
  unfold taup
  linear_combination (thp α ν β p (1 + ε) / (p : ℂ)) * h

namespace DG

theorem sum_psi_eq {g : ℕ} (hg : Squarefree g) (ε α ν β w : ℂ) :
    ∑ n ∈ g.divisors, psiN ε α ν β n * ((g / n : ℕ) : ℂ) ^ (-1 - (ε + w)) * u2 ε α ν β w (g / n)
      = 1 / (g : ℂ) := by
  have h := sum_divisors_prod_mul_prod hg (fun p => (1 - thp α ν β p (1 + ε)) / (p : ℂ))
    (fun p => (p : ℂ) ^ (-1 - (ε + w)) * (taup ε α ν β w p / (p : ℂ)))
  have e1 : ∀ n ∈ g.divisors,
      psiN ε α ν β n * ((g / n : ℕ) : ℂ) ^ (-1 - (ε + w)) * u2 ε α ν β w (g / n)
        = (∏ p ∈ n.primeFactors, (1 - thp α ν β p (1 + ε)) / (p : ℂ))
          * ∏ p ∈ (g / n).primeFactors, (p : ℂ) ^ (-1 - (ε + w)) * (taup ε α ν β w p / (p : ℂ)) := by
    intro n hn
    have hsq : Squarefree (g / n) :=
      hg.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hn))
    rw [cpow_eq_prod hsq, u2, mul_assoc, ← Finset.prod_mul_distrib]
    rfl
  calc _ = ∏ p ∈ g.primeFactors, ((1 - thp α ν β p (1 + ε)) / (p : ℂ)
          + (p : ℂ) ^ (-1 - (ε + w)) * (taup ε α ν β w p / (p : ℂ))) := by
        rw [Finset.sum_congr rfl e1]
        exact h
    _ = ∏ p ∈ g.primeFactors, (1 / (p : ℂ)) :=
        Finset.prod_congr rfl fun p hp => psi_add_prime (Nat.prime_of_mem_primeFactors hp) ε α ν β w
    _ = 1 / (g : ℂ) := by
        rw [Finset.prod_div_distrib, Finset.prod_const_one, ← Nat.cast_prod,
          Nat.prod_primeFactors_of_squarefree hg]

theorem pair_identity_aux {g a q : ℕ} (h1 : Squarefree (g * a)) (h2 : Squarefree (g * q))
    (ε α ν β w : ℂ) :
    ((g * a : ℕ) : ℂ) ^ (-1 - (ε + w)) * ((g * q : ℕ) : ℂ) ^ (ε + w) * Thq α ν β q (1 + ε)
      = ∑ n ∈ g.divisors, psiN ε α ν β n * ((g * a / n : ℕ) : ℂ) ^ (-1 - (ε + w))
          * u2 ε α ν β w (g * q / n) := by
  have hgq : Nat.Coprime g q := Nat.coprime_of_squarefree_mul h2
  have hgs : Squarefree g := h1.of_mul_left
  have hqs : Squarefree q := h2.of_mul_right
  have hg0c : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hgs.ne_zero
  have hR : ∀ n ∈ g.divisors,
      psiN ε α ν β n * ((g * a / n : ℕ) : ℂ) ^ (-1 - (ε + w)) * u2 ε α ν β w (g * q / n)
        = (a : ℂ) ^ (-1 - (ε + w)) * u2 ε α ν β w q
          * (psiN ε α ν β n * ((g / n : ℕ) : ℂ) ^ (-1 - (ε + w)) * u2 ε α ν β w (g / n)) := by
    intro n hn
    have hnd : n ∣ g := Nat.dvd_of_mem_divisors hn
    have hn0 : 0 < n := Nat.pos_of_mem_divisors hn
    obtain ⟨m, hm⟩ := hnd
    have e0 : g / n = m := by
      rw [hm]
      exact Nat.mul_div_cancel_left m hn0
    have e1 : g * a / n = m * a := by
      rw [hm, mul_assoc]
      exact Nat.mul_div_cancel_left _ hn0
    have e2 : g * q / n = m * q := by
      rw [hm, mul_assoc]
      exact Nat.mul_div_cancel_left _ hn0
    have hcop : Nat.Coprime m q :=
      Nat.Coprime.coprime_dvd_left ⟨n, by rw [hm, mul_comm]⟩ hgq
    rw [e0, e1, e2, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, u2_mul hcop]
    ring
  rw [Finset.sum_congr rfl hR, ← Finset.mul_sum, sum_psi_eq hgs]
  have hgg : (g : ℂ) ^ (-1 - (ε + w)) * (g : ℂ) ^ (ε + w) = 1 / (g : ℂ) := by
    rw [← Complex.cpow_add _ _ hg0c, show -1 - (ε + w) + (ε + w) = -1 by ring,
      Complex.cpow_neg_one, one_div]
  have hq' := cpow_mul_Thq_eq_u2 hqs ε α ν β w
  rw [Nat.cast_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow,
    Complex.natCast_mul_natCast_cpow]
  linear_combination ((a : ℂ) ^ (-1 - (ε + w)) * (q : ℂ) ^ (ε + w) * Thq α ν β q (1 + ε)) * hgg
    + ((a : ℂ) ^ (-1 - (ε + w)) * (1 / (g : ℂ))) * hq'

end DG

theorem pair_identity {k₁ k₂ : ℕ} (h1 : Squarefree k₁) (h2 : Squarefree k₂) (ε α ν β w : ℂ) :
    (k₁ : ℂ) ^ (-1 - (ε + w)) * (k₂ : ℂ) ^ (ε + w) * Thq α ν β (k₂ / Nat.gcd k₁ k₂) (1 + ε)
      = ∑ n ∈ (Nat.gcd k₁ k₂).divisors, psiN ε α ν β n * ((k₁ / n : ℕ) : ℂ) ^ (-1 - (ε + w))
          * u2 ε α ν β w (k₂ / n) := by
  have hg0 : 0 < Nat.gcd k₁ k₂ := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero h1.ne_zero)
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left k₁ k₂
  obtain ⟨q, hq⟩ := Nat.gcd_dvd_right k₁ k₂
  have hqq : k₂ / Nat.gcd k₁ k₂ = q := Nat.div_eq_of_eq_mul_right hg0 hq
  rw [hqq]
  generalize Nat.gcd k₁ k₂ = g at ha hq ⊢
  subst ha hq
  exact DG.pair_identity_aux h1 h2 ε α ν β w

namespace DG

theorem sum_divisors_gcd (f : ℕ → ℂ) {N k₁ k₂ : ℕ} (h₁ : k₁ ∈ Finset.Icc 1 N) :
    ∑ n ∈ (Nat.gcd k₁ k₂).divisors, f n
      = ∑ n ∈ Finset.Icc 1 N, if n ∣ k₁ ∧ n ∣ k₂ then f n else 0 := by
  rw [Finset.mem_Icc] at h₁
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext n
  rw [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨⟨hn1, hn2⟩, _⟩
    have hk : 0 < k₁ := h₁.1
    exact ⟨⟨Nat.pos_of_dvd_of_pos hn1 hk, (Nat.le_of_dvd hk hn1).trans h₁.2⟩, hn1, hn2⟩
  · rintro ⟨_, hn1, hn2⟩
    refine ⟨⟨hn1, hn2⟩, ?_⟩
    exact Nat.gcd_ne_zero_left (by omega)

theorem sum_multiples (f : ℕ → ℂ) (N : ℕ) {n : ℕ} (hn0 : 0 < n) :
    ∑ k ∈ Finset.Icc 1 N, (if n ∣ k then f k else 0) = ∑ a ∈ Finset.Icc 1 (N / n), f (n * a) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun a => n * a) (fun k => k / n) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_Icc] at ha
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.mul_pos hn0 ha.1, ?_⟩, dvd_mul_right n a⟩
    calc n * a ≤ n * (N / n) := Nat.mul_le_mul_left n ha.2
      _ ≤ N := Nat.mul_div_le N n
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    rw [Finset.mem_Icc]
    obtain ⟨⟨hk1, hkN⟩, c, rfl⟩ := hk
    rw [Nat.mul_div_cancel_left c hn0]
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos c with h | h
      · subst h
        simp at hk1
      · exact h
    · exact (Nat.le_div_iff_mul_le hn0).mpr (by rw [mul_comm]; exact hkN)
  · intro a _
    exact Nat.mul_div_cancel_left a hn0
  · intro k hk
    rw [Finset.mem_filter] at hk
    exact Nat.mul_div_cancel' hk.2
  · intro a _
    rfl

theorem sum_moebius_mul (G : ℕ → ℂ) (M n : ℕ) :
    ∑ a ∈ Finset.Icc 1 M, (μ (n * a) : ℂ) * G a
      = (μ n : ℂ) * ∑ a ∈ (Finset.Icc 1 M).filter (fun a => Nat.Coprime a n), (μ a : ℂ) * G a := by
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hc : Nat.Coprime a n
  · rw [if_pos hc, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc.symm]
    push_cast
    ring
  · rw [if_neg hc]
    have h0 : μ (n * a) = 0 := by
      apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
      intro hsq
      exact hc (Nat.coprime_of_squarefree_mul hsq).symm
    rw [h0]
    simp

theorem sum_A (y : ℝ) (lam : ℂ) {n : ℕ} (hn0 : 0 < n) :
    ∑ k ∈ Finset.Icc 1 ⌊y⌋₊, (if n ∣ k then (μ k : ℂ) * (Pm y k : ℂ) * ((k / n : ℕ) : ℂ) ^ (-1 - lam)
        else 0)
      = (μ n : ℂ) * AAn y lam n := by
  rw [sum_multiples _ _ hn0]
  have e : ∀ a ∈ Finset.Icc 1 (⌊y⌋₊ / n),
      (μ (n * a) : ℂ) * (Pm y (n * a) : ℂ) * ((n * a / n : ℕ) : ℂ) ^ (-1 - lam)
        = (μ (n * a) : ℂ) * ((a : ℂ) ^ (-1 - lam) * (Pm y (n * a) : ℂ)) := by
    intro a _
    rw [Nat.mul_div_cancel_left a hn0]
    ring
  rw [Finset.sum_congr rfl e, sum_moebius_mul, AAn, Nat.floor_div_natCast]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem sum_B (y : ℝ) (ε α ν β w : ℂ) {n : ℕ} (hn0 : 0 < n) :
    ∑ k ∈ Finset.Icc 1 ⌊y⌋₊, (if n ∣ k then (μ k : ℂ) * (Pm y k : ℂ) * u2 ε α ν β w (k / n)
        else 0)
      = (μ n : ℂ) * QQn y ε α ν β w n := by
  rw [sum_multiples _ _ hn0]
  have e : ∀ a ∈ Finset.Icc 1 (⌊y⌋₊ / n),
      (μ (n * a) : ℂ) * (Pm y (n * a) : ℂ) * u2 ε α ν β w (n * a / n)
        = (μ (n * a) : ℂ) * (u2 ε α ν β w a * (Pm y (n * a) : ℂ)) := by
    intro a _
    rw [Nat.mul_div_cancel_left a hn0]
    ring
  rw [Finset.sum_congr rfl e, sum_moebius_mul, QQn, Nat.floor_div_natCast]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hs : Squarefree a
  · rw [u2_eq_div hs]
    ring
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
    simp

end DG

theorem SS_diag (y : ℝ) (ε α ν β w : ℂ) :
    SS y ε α ν β w
      = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((μ n : ℂ)) ^ 2 * psiN ε α ν β n * AAn y (ε + w) n
          * QQn y ε α ν β w n := by
  set N := ⌊y⌋₊ with hN
  set A : ℕ → ℕ → ℂ := fun n k =>
    if n ∣ k then (μ k : ℂ) * (Pm y k : ℂ) * ((k / n : ℕ) : ℂ) ^ (-1 - (ε + w)) else 0 with hA
  set B : ℕ → ℕ → ℂ := fun n k =>
    if n ∣ k then (μ k : ℂ) * (Pm y k : ℂ) * u2 ε α ν β w (k / n) else 0 with hB
  have hstep : ∀ k₁ ∈ Finset.Icc 1 N, ∀ k₂ ∈ Finset.Icc 1 N,
      (((μ k₁ : ℝ) * Pm y k₁ * ((μ k₂ : ℝ) * Pm y k₂) : ℝ) : ℂ) *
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
      have hl : (((μ k₁ : ℝ) * Pm y k₁ * ((μ k₂ : ℝ) * Pm y k₂) : ℝ) : ℂ)
          = (μ k₁ : ℂ) * (Pm y k₁ : ℂ) * ((μ k₂ : ℂ) * (Pm y k₂ : ℂ)) := by
        push_cast
        ring
      rw [hl]
      symm
      rcases h0 with h | h
      · rw [h]
        simp only [zero_mul]
        refine Finset.sum_eq_zero fun n _ => ?_
        rw [hA]
        simp only [h, zero_mul, ite_self, mul_zero]
      · rw [h]
        simp only [zero_mul, mul_zero]
        refine Finset.sum_eq_zero fun n _ => ?_
        rw [hB]
        simp only [h, zero_mul, ite_self, mul_zero]
  unfold SS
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
  rw [e2, hA, hB, DG.sum_A y (ε + w) hn0, DG.sum_B y ε α ν β w hn0]
  ring

end BHB.MTP
end
end Src_BHB_MainTP_Diag

section Src_BHB_MainTP_Local

open MeasureTheory Complex
open scoped BigOperators Nat Real

noncomputable section

namespace BHB.MTP

namespace LO

theorem exp_le_of_le {x : ℝ} (hx : x ≤ 7 / 100) : Real.exp x ≤ 27 / 25 := by
  have h1 : Real.exp x ≤ Real.exp (7 / 100) := Real.exp_le_exp.mpr hx
  have h2 : 1 - 7 / 100 ≤ Real.exp (-(7 / 100 : ℝ)) := by
    have := Real.add_one_le_exp (-(7 / 100 : ℝ))
    linarith
  have h3 : Real.exp (7 / 100) * Real.exp (-(7 / 100 : ℝ)) = 1 := by
    rw [← Real.exp_add]
    simp
  have h4 := Real.exp_pos (7 / 100 : ℝ)
  nlinarith

theorem hasDerivAt_cexp_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => exp (c * (t : ℂ))) (c * exp (c * (t : ℂ))) t := by
  have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) (c * 1) t := h0.const_mul c
  exact h1.cexp.congr_deriv (by ring)

theorem hasDerivAt_mul_cexp_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => c * exp (c * (t : ℂ))) (c * (c * exp (c * (t : ℂ)))) t :=
  (hasDerivAt_cexp_mul c t).const_mul c

theorem contDiff_cexp_mul (c : ℂ) (n : ℕ) : ContDiff ℝ n (fun t : ℝ => exp (c * (t : ℂ))) :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

theorem norm_cexp_mul_le {ρ ly : ℝ} (hρ : 0 < ρ) (hly : ρ * ly ≤ 1 / 100) {c : ℂ}
    (hc : ‖c‖ ≤ 7 * ρ) {t : ℝ} (ht : t ∈ Set.Icc 0 ly) : ‖exp (c * (t : ℂ))‖ ≤ 27 / 25 := by
  rw [Complex.norm_exp]
  apply exp_le_of_le
  have h1 : (c * (t : ℂ)).re ≤ ‖c * (t : ℂ)‖ := Complex.re_le_norm _
  have h2 : ‖c * (t : ℂ)‖ = ‖c‖ * t := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  have h3 : ‖c‖ * t ≤ 7 * ρ * ly := mul_le_mul hc ht.2 ht.1 (by positivity)
  linarith

theorem norm_five_le (a b c d e : ℂ) :
    ‖a - b + (c - d) - e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
  have h1 := norm_sub_le (a - b + (c - d)) e
  have h2 := norm_add_le (a - b) (c - d)
  have h3 := norm_sub_le a b
  have h4 := norm_sub_le c d
  linarith

theorem norm_exponents {ρ : ℝ} {ε α ν β w : ℂ}
    (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) :
    ‖ε + w‖ ≤ 7 * ρ ∧ ‖w - ν‖ ≤ 2 * ρ ∧ ‖w - ν - β‖ ≤ 3 * ρ ∧ ‖w - α‖ ≤ 2 * ρ := by
  have h1 := norm_add_le ε w
  have h2 := norm_sub_le w ν
  have h3 := norm_sub_le (w - ν) β
  have h4 := norm_sub_le w α
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end LO

theorem msh_zero (ε α ν β w : ℂ) : msh ε α ν β w 0 = 0 := by
  unfold msh
  simp

theorem contDiff_msh (ε α ν β w : ℂ) (n : ℕ) : ContDiff ℝ n (msh ε α ν β w) := by
  have h : ContDiff ℝ n (fun t : ℝ =>
      (exp ((ε + w) * (t : ℂ)) - exp (w * (t : ℂ)))
        + (exp ((w - ν) * (t : ℂ)) - exp ((w - ν - β) * (t : ℂ)))
        + (1 - exp ((w - α) * (t : ℂ)))) :=
    (((LO.contDiff_cexp_mul (ε + w) n).sub (LO.contDiff_cexp_mul w n)).add
      ((LO.contDiff_cexp_mul (w - ν) n).sub (LO.contDiff_cexp_mul (w - ν - β) n))).add
      (contDiff_const.sub (LO.contDiff_cexp_mul (w - α) n))
  exact h

theorem hasDerivAt_msh (ε α ν β w : ℂ) (t : ℝ) :
    HasDerivAt (msh ε α ν β w)
      ((ε + w) * exp ((ε + w) * t) - w * exp (w * t) + ((w - ν) * exp ((w - ν) * t)
        - (w - ν - β) * exp ((w - ν - β) * t)) - (w - α) * exp ((w - α) * t)) t := by
  have h : HasDerivAt (fun t : ℝ =>
      (exp ((ε + w) * (t : ℂ)) - exp (w * (t : ℂ)))
        + (exp ((w - ν) * (t : ℂ)) - exp ((w - ν - β) * (t : ℂ)))
        + (1 - exp ((w - α) * (t : ℂ))))
      (((ε + w) * exp ((ε + w) * t) - w * exp (w * t))
        + ((w - ν) * exp ((w - ν) * t) - (w - ν - β) * exp ((w - ν - β) * t))
        + (0 - (w - α) * exp ((w - α) * t))) t :=
    (((LO.hasDerivAt_cexp_mul (ε + w) t).fun_sub (LO.hasDerivAt_cexp_mul w t)).fun_add
      ((LO.hasDerivAt_cexp_mul (w - ν) t).fun_sub (LO.hasDerivAt_cexp_mul (w - ν - β) t))).fun_add
      ((hasDerivAt_const t (1 : ℂ)).fun_sub (LO.hasDerivAt_cexp_mul (w - α) t))
  have h' : HasDerivAt (msh ε α ν β w)
      (((ε + w) * exp ((ε + w) * t) - w * exp (w * t))
        + ((w - ν) * exp ((w - ν) * t) - (w - ν - β) * exp ((w - ν - β) * t))
        + (0 - (w - α) * exp ((w - α) * t))) t := h
  exact h'.congr_deriv (by ring)

theorem deriv_msh (ε α ν β w : ℂ) :
    deriv (msh ε α ν β w) = fun t : ℝ =>
      (ε + w) * exp ((ε + w) * t) - w * exp (w * t) + ((w - ν) * exp ((w - ν) * t)
        - (w - ν - β) * exp ((w - ν - β) * t)) - (w - α) * exp ((w - α) * t) :=
  funext fun t => (hasDerivAt_msh ε α ν β w t).deriv

theorem hasDerivAt_deriv_msh (ε α ν β w : ℂ) (t : ℝ) :
    HasDerivAt (deriv (msh ε α ν β w))
      ((ε + w) * ((ε + w) * exp ((ε + w) * t)) - w * (w * exp (w * t))
        + ((w - ν) * ((w - ν) * exp ((w - ν) * t))
          - (w - ν - β) * ((w - ν - β) * exp ((w - ν - β) * t)))
        - (w - α) * ((w - α) * exp ((w - α) * t))) t := by
  rw [deriv_msh]
  exact (((LO.hasDerivAt_mul_cexp_mul (ε + w) t).fun_sub (LO.hasDerivAt_mul_cexp_mul w t)).fun_add
    ((LO.hasDerivAt_mul_cexp_mul (w - ν) t).fun_sub
      (LO.hasDerivAt_mul_cexp_mul (w - ν - β) t))).fun_sub
    (LO.hasDerivAt_mul_cexp_mul (w - α) t)

theorem norm_deriv_msh_le {ρ ly : ℝ} (hρ : 0 < ρ) (hly : ρ * ly ≤ 1 / 100) {ε α ν β w : ℂ}
    (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 ly) : ‖deriv (msh ε α ν β w) t‖ ≤ 20 * ρ := by
  obtain ⟨n1, n2, n3, n4⟩ := LO.norm_exponents hε hα hν hβ hw
  rw [(hasDerivAt_msh ε α ν β w t).deriv]
  have hterm : ∀ {c : ℂ} {a : ℝ}, ‖c‖ ≤ a → a ≤ 7 * ρ →
      ‖c * exp (c * (t : ℂ))‖ ≤ a * (27 / 25) := by
    intro c a hc ha
    rw [norm_mul]
    exact mul_le_mul hc (LO.norm_cexp_mul_le hρ hly (hc.trans ha) ht) (norm_nonneg _)
      ((norm_nonneg _).trans hc)
  have t1 := hterm n1 le_rfl
  have t2 := hterm hw (by linarith)
  have t3 := hterm n2 (by linarith)
  have t4 := hterm n3 (by linarith)
  have t5 := hterm n4 (by linarith)
  have h5 := LO.norm_five_le ((ε + w) * exp ((ε + w) * t)) (w * exp (w * t))
    ((w - ν) * exp ((w - ν) * t)) ((w - ν - β) * exp ((w - ν - β) * t))
    ((w - α) * exp ((w - α) * t))
  linarith

theorem norm_deriv2_msh_le {ρ ly : ℝ} (hρ : 0 < ρ) (hly : ρ * ly ≤ 1 / 100) {ε α ν β w : ℂ}
    (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 ly) : ‖deriv (deriv (msh ε α ν β w)) t‖ * ly ≤ ρ := by
  obtain ⟨n1, n2, n3, n4⟩ := LO.norm_exponents hε hα hν hβ hw
  have hly0 : 0 ≤ ly := ht.1.trans ht.2
  rw [(hasDerivAt_deriv_msh ε α ν β w t).deriv]
  have hterm : ∀ {c : ℂ} {a : ℝ}, ‖c‖ ≤ a → a ≤ 7 * ρ →
      ‖c * (c * exp (c * (t : ℂ)))‖ ≤ a ^ 2 * (27 / 25) := by
    intro c a hc ha
    have ha0 : 0 ≤ a := (norm_nonneg _).trans hc
    rw [norm_mul, norm_mul, ← mul_assoc, pow_two]
    exact mul_le_mul (mul_le_mul hc hc (norm_nonneg _) ha0)
      (LO.norm_cexp_mul_le hρ hly (hc.trans ha) ht) (norm_nonneg _) (mul_nonneg ha0 ha0)
  have t1 := hterm n1 le_rfl
  have t2 := hterm hw (by linarith)
  have t3 := hterm n2 (by linarith)
  have t4 := hterm n3 (by linarith)
  have t5 := hterm n4 (by linarith)
  have h5 := LO.norm_five_le ((ε + w) * ((ε + w) * exp ((ε + w) * t))) (w * (w * exp (w * t)))
    ((w - ν) * ((w - ν) * exp ((w - ν) * t)))
    ((w - ν - β) * ((w - ν - β) * exp ((w - ν - β) * t)))
    ((w - α) * ((w - α) * exp ((w - α) * t)))
  have hb : ‖(ε + w) * ((ε + w) * exp ((ε + w) * t)) - w * (w * exp (w * t))
        + ((w - ν) * ((w - ν) * exp ((w - ν) * t))
          - (w - ν - β) * ((w - ν - β) * exp ((w - ν - β) * t)))
        - (w - α) * ((w - α) * exp ((w - α) * t))‖ ≤ 67 * (27 / 25) * ρ ^ 2 := by
    nlinarith
  calc _ ≤ 67 * (27 / 25) * ρ ^ 2 * ly := mul_le_mul_of_nonneg_right hb hly0
    _ = 67 * (27 / 25) * ρ * (ρ * ly) := by ring
    _ ≤ 67 * (27 / 25) * ρ * (1 / 100) := mul_le_mul_of_nonneg_left hly (by positivity)
    _ ≤ ρ := by linarith

theorem norm_msh_le {ρ ly : ℝ} (hρ : 0 < ρ) (hly : ρ * ly ≤ 1 / 100) {ε α ν β w : ℂ}
    (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 ly) : ‖msh ε α ν β w t‖ ≤ 20 * ρ * t := by
  have h := (convex_Icc (0 : ℝ) ly).norm_image_sub_le_of_norm_deriv_le
    (f := msh ε α ν β w) (C := 20 * ρ)
    (fun x _ => (hasDerivAt_msh ε α ν β w x).differentiableAt)
    (fun x hx => norm_deriv_msh_le hρ hly hε hα hν hβ hw hx)
    (Set.left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  rw [msh_zero, sub_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] at h
  exact h

theorem thp_one_add_eq {p : ℕ} (hp : p.Prime) (ε α ν β : ℂ) :
    thp α ν β p (1 + ε)
      = 1 - (1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-ε)) * (1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-ε - α))
          * (1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-ε - ν - β))
          / ((1 - (p : ℂ)⁻¹) * (1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-ε - ν))) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have key : ∀ z : ℂ, (p : ℂ) ^ (-(1 + ε) - z) = (p : ℂ)⁻¹ * (p : ℂ) ^ (-ε - z) := by
    intro z
    rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hp0]
    congr 1
    ring
  have k0 : (p : ℂ) ^ (-(1 + ε)) = (p : ℂ)⁻¹ * (p : ℂ) ^ (-ε) := by
    have := key 0
    simpa using this
  have k3 : (p : ℂ) ^ (-(1 + ε) - ν - β) = (p : ℂ)⁻¹ * (p : ℂ) ^ (-ε - ν - β) := by
    have := key (ν + β)
    rwa [show -(1 + ε) - (ν + β) = -(1 + ε) - ν - β by ring,
      show -ε - (ν + β) = -ε - ν - β by ring] at this
  have hfrac : (p : ℂ) / ((p : ℂ) - 1) = (1 - (p : ℂ)⁻¹)⁻¹ := by
    have : 1 - (p : ℂ)⁻¹ = ((p : ℂ) - 1) / p := by
      field_simp
    rw [this, inv_div]
  have hdd : ∀ a b c : ℂ, a / (b * c) = b⁻¹ * (a / c) := by
    intro a b c
    rw [mul_comm b c, ← div_div]
    ring
  unfold thp
  rw [k0, key α, k3, key ν, hfrac, hdd]

theorem one_sub_cpow_mul_Ep {p : ℕ} (hp : p.Prime) (ε α ν β w : ℂ) :
    1 - (p : ℂ) ^ (ε + w) * ((p : ℂ) ^ (-ε) * (1 + (p : ℂ) ^ (-α) + (p : ℂ) ^ (-ν - β)
        - (p : ℂ) ^ (-ν)) - 1)
      = msh ε α ν β w (Real.log p) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have key : ∀ z : ℂ, (p : ℂ) ^ z = exp (z * ((Real.log p : ℝ) : ℂ)) := by
    intro z
    rw [Complex.cpow_def_of_ne_zero hp0, ← Complex.natCast_log, mul_comm]
  unfold msh
  rw [key (ε + w), key (-ε), key (-α), key (-ν - β), key (-ν)]
  set L : ℂ := ((Real.log p : ℝ) : ℂ) with hL
  have h1 : exp ((ε + w) * L) * exp (-ε * L) = exp (w * L) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have h2 : exp ((ε + w) * L) * exp (-ε * L) * exp (-α * L) = exp ((w - α) * L) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  have h3 : exp ((ε + w) * L) * exp (-ε * L) * exp ((-ν - β) * L) = exp ((w - ν - β) * L) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  have h4 : exp ((ε + w) * L) * exp (-ε * L) * exp (-ν * L) = exp ((w - ν) * L) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  linear_combination -h1 - h2 - h3 + h4

namespace LO

theorem norm_cpow_neg_sub_one_le {p : ℕ} (hp : p.Prime) {u : ℂ} (hu : ‖u‖ * Real.log p ≤ 1) :
    ‖(p : ℂ) ^ (-u) - 1‖ ≤ 2 * (‖u‖ * Real.log p) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hlog : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  rw [Complex.cpow_def_of_ne_zero hp0, ← Complex.natCast_log]
  have hn : ‖((Real.log p : ℝ) : ℂ) * (-u)‖ = ‖u‖ * Real.log p := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog, mul_comm]
  have := Complex.norm_exp_sub_one_le (x := ((Real.log p : ℝ) : ℂ) * (-u)) (by rw [hn]; exact hu)
  rwa [hn] at this

theorem norm_cpow_le {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : ‖z‖ * Real.log p ≤ 7 / 100) :
    ‖(p : ℂ) ^ z‖ ≤ 27 / 25 := by
  have hlog : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [Complex.norm_natCast_cpow_of_pos hp.pos, Real.rpow_def_of_pos hpr]
  apply exp_le_of_le
  have h1 : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have h2 : Real.log p * z.re ≤ Real.log p * ‖z‖ := mul_le_mul_of_nonneg_left h1 hlog
  linarith

def numA (X d₁ d₂ d₃ d₄ : ℂ) : ℂ :=
  (1 - X) ^ 2 * (d₁ + d₂ + d₃ - d₄) - (1 - X) * X * (d₁ * d₂ + d₁ * d₃ + d₂ * d₃)
    + X ^ 2 * (d₁ * d₂ * d₃)

def numB (X d₁ d₂ d₃ d₄ : ℂ) : ℂ :=
  -((1 - X) * (d₁ * d₂ + d₁ * d₃ + d₂ * d₃)) + X * (d₁ * d₂ * d₃)
    + (1 - X) * ((d₁ + d₂ + d₃) * d₄) - (1 - X) * d₄ ^ 2

def den (X d₄ : ℂ) : ℂ := (1 - X) * (1 - X * (1 + d₄))

theorem alg_a (X d₁ d₂ d₃ d₄ : ℂ) (hD : den X d₄ ≠ 0) :
    1 - (1 - X * (1 + d₁)) * (1 - X * (1 + d₂)) * (1 - X * (1 + d₃)) / den X d₄ - X
      = X * numA X d₁ d₂ d₃ d₄ / den X d₄ := by
  rw [eq_div_iff hD, sub_mul, sub_mul, div_mul_cancel₀ _ hD]
  unfold numA den
  ring

theorem alg_b (X d₁ d₂ d₃ d₄ : ℂ) (hX : X ≠ 0) (hD : den X d₄ ≠ 0) :
    X⁻¹ * (1 - (1 - X * (1 + d₁)) * (1 - X * (1 + d₂)) * (1 - X * (1 + d₃)) / den X d₄)
        - (1 + d₁ + d₂ + d₃ - d₄)
      = X * numB X d₁ d₂ d₃ d₄ / den X d₄ := by
  rw [eq_div_iff hD, sub_mul, mul_assoc, sub_mul, div_mul_cancel₀ _ hD]
  unfold numB den
  field_simp
  ring

theorem bounds {x D : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 2) (hD : D ≤ 16 / 100) {d₁ d₂ d₃ d₄ : ℂ}
    (h₁ : ‖d₁‖ ≤ D) (h₂ : ‖d₂‖ ≤ D) (h₃ : ‖d₃‖ ≤ D) (h₄ : ‖d₄‖ ≤ D) :
    0 < ‖den x d₄‖ ∧ ‖numA x d₁ d₂ d₃ d₄‖ ≤ 6 * D * ‖den x d₄‖
      ∧ ‖numA x d₁ d₂ d₃ d₄‖ ≤ ‖den x d₄‖ ∧ ‖numB x d₁ d₂ d₃ d₄‖ ≤ 3 * D * ‖den x d₄‖ := by
  have hD0 : 0 ≤ D := (norm_nonneg _).trans h₁
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 - x := ⟨_, rfl⟩
  have ha1 : 1 / 2 ≤ a := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hxa : x ≤ a := by linarith
  have hac : (1 - (x : ℂ)) = (a : ℂ) := by
    rw [ha]
    push_cast
    ring
  have hna : ‖(a : ℂ)‖ = a := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0]
  have hnx : ‖(x : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0.le]
  have hD2 : D ^ 2 ≤ 16 / 100 * D := by nlinarith
  have hD3 : D ^ 3 ≤ 16 / 100 * (16 / 100 * D) := by nlinarith [mul_nonneg hD0 hD0]

  have hden : a ^ 2 * (1 - D) ≤ ‖den x d₄‖ := by
    unfold den
    have e : (1 : ℂ) - x * (1 + d₄) = (a : ℂ) - x * d₄ := by
      rw [← hac]
      ring
    rw [hac, norm_mul, hna, e]
    have h := norm_sub_norm_le (a : ℂ) ((x : ℂ) * d₄)
    rw [hna, norm_mul, hnx] at h
    have h' : x * ‖d₄‖ ≤ a * D := mul_le_mul hxa h₄ (norm_nonneg _) ha0
    have h'' : a - a * D ≤ ‖(a : ℂ) - x * d₄‖ := by linarith
    calc a ^ 2 * (1 - D) = a * (a - a * D) := by ring
      _ ≤ a * ‖(a : ℂ) - x * d₄‖ := mul_le_mul_of_nonneg_left h'' ha0
  have ha2 : (1 : ℝ) / 4 ≤ a ^ 2 := by nlinarith
  have hdenpos : 0 < ‖den x d₄‖ := by
    have : 0 < a ^ 2 * (1 - D) := by
      have : (0 : ℝ) < 1 - D := by linarith
      positivity
    linarith

  have hmul : ∀ {u v : ℂ}, ‖u‖ ≤ D → ‖v‖ ≤ D → ‖u * v‖ ≤ D ^ 2 := by
    intro u v hu hv
    rw [norm_mul, pow_two]
    exact mul_le_mul hu hv (norm_nonneg _) hD0
  have hs0 : ‖d₁ + d₂ + d₃‖ ≤ 3 * D := by
    have h1 := norm_add_le (d₁ + d₂) d₃
    have h2 := norm_add_le d₁ d₂
    linarith
  have hs1 : ‖d₁ + d₂ + d₃ - d₄‖ ≤ 4 * D := by
    have h1 := norm_sub_le (d₁ + d₂ + d₃) d₄
    linarith
  have hs2 : ‖d₁ * d₂ + d₁ * d₃ + d₂ * d₃‖ ≤ 3 * D ^ 2 := by
    have h1 := norm_add_le (d₁ * d₂ + d₁ * d₃) (d₂ * d₃)
    have h2 := norm_add_le (d₁ * d₂) (d₁ * d₃)
    have h3 := hmul h₁ h₂
    have h4 := hmul h₁ h₃
    have h5 := hmul h₂ h₃
    linarith
  have hs3 : ‖d₁ * d₂ * d₃‖ ≤ D ^ 3 := by
    rw [norm_mul, pow_succ]
    exact mul_le_mul (hmul h₁ h₂) h₃ (norm_nonneg _) (by positivity)
  have hs4 : ‖(d₁ + d₂ + d₃) * d₄‖ ≤ 3 * D ^ 2 := by
    rw [norm_mul]
    calc ‖d₁ + d₂ + d₃‖ * ‖d₄‖ ≤ 3 * D * D :=
          mul_le_mul hs0 h₄ (norm_nonneg _) (by positivity)
      _ = 3 * D ^ 2 := by ring
  have hs5 : ‖d₄ ^ 2‖ ≤ D ^ 2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h₄ 2
  have hax : a * x ≤ a ^ 2 := by nlinarith
  have hxx : x ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hx0.le hxa 2

  have hA : ‖numA x d₁ d₂ d₃ d₄‖ ≤ a ^ 2 * (4 * D + 3 * D ^ 2 + D ^ 3) := by
    unfold numA
    rw [hac]
    have t1 : ‖(a : ℂ) ^ 2 * (d₁ + d₂ + d₃ - d₄)‖ ≤ a ^ 2 * (4 * D) := by
      rw [norm_mul, norm_pow, hna]
      exact mul_le_mul_of_nonneg_left hs1 (by positivity)
    have t2 : ‖(a : ℂ) * x * (d₁ * d₂ + d₁ * d₃ + d₂ * d₃)‖ ≤ a ^ 2 * (3 * D ^ 2) := by
      rw [norm_mul, norm_mul, hna, hnx]
      exact mul_le_mul hax hs2 (norm_nonneg _) (by positivity)
    have t3 : ‖(x : ℂ) ^ 2 * (d₁ * d₂ * d₃)‖ ≤ a ^ 2 * D ^ 3 := by
      rw [norm_mul, norm_pow, hnx]
      exact mul_le_mul hxx hs3 (norm_nonneg _) (by positivity)
    have h1 := norm_add_le ((a : ℂ) ^ 2 * (d₁ + d₂ + d₃ - d₄)
      - (a : ℂ) * x * (d₁ * d₂ + d₁ * d₃ + d₂ * d₃)) ((x : ℂ) ^ 2 * (d₁ * d₂ * d₃))
    have h2 := norm_sub_le ((a : ℂ) ^ 2 * (d₁ + d₂ + d₃ - d₄))
      ((a : ℂ) * x * (d₁ * d₂ + d₁ * d₃ + d₂ * d₃))
    calc _ ≤ a ^ 2 * (4 * D) + a ^ 2 * (3 * D ^ 2) + a ^ 2 * D ^ 3 := by linarith
      _ = a ^ 2 * (4 * D + 3 * D ^ 2 + D ^ 3) := by ring

  have hB : ‖numB x d₁ d₂ d₃ d₄‖ ≤ a * (7 * D ^ 2 + D ^ 3) := by
    unfold numB
    rw [hac]
    have t1 : ‖(a : ℂ) * (d₁ * d₂ + d₁ * d₃ + d₂ * d₃)‖ ≤ a * (3 * D ^ 2) := by
      rw [norm_mul, hna]
      exact mul_le_mul_of_nonneg_left hs2 ha0
    have t2 : ‖(x : ℂ) * (d₁ * d₂ * d₃)‖ ≤ a * D ^ 3 := by
      rw [norm_mul, hnx]
      exact mul_le_mul hxa hs3 (norm_nonneg _) ha0
    have t3 : ‖(a : ℂ) * ((d₁ + d₂ + d₃) * d₄)‖ ≤ a * (3 * D ^ 2) := by
      rw [norm_mul, hna]
      exact mul_le_mul_of_nonneg_left hs4 ha0
    have t4 : ‖(a : ℂ) * d₄ ^ 2‖ ≤ a * D ^ 2 := by
      rw [norm_mul, hna]
      exact mul_le_mul_of_nonneg_left hs5 ha0
    have h1 := norm_sub_le (-((a : ℂ) * (d₁ * d₂ + d₁ * d₃ + d₂ * d₃)) + (x : ℂ) * (d₁ * d₂ * d₃)
      + (a : ℂ) * ((d₁ + d₂ + d₃) * d₄)) ((a : ℂ) * d₄ ^ 2)
    have h2 := norm_add_le (-((a : ℂ) * (d₁ * d₂ + d₁ * d₃ + d₂ * d₃))
      + (x : ℂ) * (d₁ * d₂ * d₃)) ((a : ℂ) * ((d₁ + d₂ + d₃) * d₄))
    have h3 := norm_add_le (-((a : ℂ) * (d₁ * d₂ + d₁ * d₃ + d₂ * d₃)))
      ((x : ℂ) * (d₁ * d₂ * d₃))
    rw [norm_neg] at h3
    calc _ ≤ a * (3 * D ^ 2) + a * D ^ 3 + a * (3 * D ^ 2) + a * D ^ 2 := by linarith
      _ = a * (7 * D ^ 2 + D ^ 3) := by ring
  refine ⟨hdenpos, ?_, ?_, ?_⟩
  ·
    have h1 : 4 * D + 3 * D ^ 2 + D ^ 3 ≤ 6 * D * (1 - D) := by nlinarith
    calc ‖numA x d₁ d₂ d₃ d₄‖ ≤ a ^ 2 * (4 * D + 3 * D ^ 2 + D ^ 3) := hA
      _ ≤ a ^ 2 * (6 * D * (1 - D)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 6 * D * (a ^ 2 * (1 - D)) := by ring
      _ ≤ 6 * D * ‖den x d₄‖ := mul_le_mul_of_nonneg_left hden (by positivity)
  · have h1 : 4 * D + 3 * D ^ 2 + D ^ 3 ≤ 1 - D := by nlinarith
    calc ‖numA x d₁ d₂ d₃ d₄‖ ≤ a ^ 2 * (4 * D + 3 * D ^ 2 + D ^ 3) := hA
      _ ≤ a ^ 2 * (1 - D) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ‖den x d₄‖ := hden
  ·
    have h1 : 7 * D ^ 2 + D ^ 3 ≤ 3 / 2 * D * (1 - D) := by nlinarith
    have h2 : 3 / 2 * D * (1 - D) ≤ 3 * a * D * (1 - D) := by
      have : 0 ≤ D * (1 - D) := mul_nonneg hD0 (by linarith)
      nlinarith
    calc ‖numB x d₁ d₂ d₃ d₄‖ ≤ a * (7 * D ^ 2 + D ^ 3) := hB
      _ ≤ a * (3 * a * D * (1 - D)) := mul_le_mul_of_nonneg_left (h1.trans h2) ha0
      _ = 3 * D * (a ^ 2 * (1 - D)) := by ring
      _ ≤ 3 * D * ‖den x d₄‖ := mul_le_mul_of_nonneg_left hden (by positivity)

theorem core {ρ : ℝ} {p : ℕ} (hp : p.Prime) (hρ : 0 < ρ) (hρp : ρ * Real.log p ≤ 1 / 100)
    {ε α ν β : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ) :
    ‖thp α ν β p (1 + ε) - (p : ℂ)⁻¹‖ ≤ 96 * (ρ * Real.log p) / p
    ∧ ‖1 - thp α ν β p (1 + ε)‖ ≤ 1
    ∧ ‖(p : ℂ) * thp α ν β p (1 + ε) - ((p : ℂ) ^ (-ε) * (1 + (p : ℂ) ^ (-α)
          + (p : ℂ) ^ (-ν - β) - (p : ℂ) ^ (-ν)) - 1)‖ ≤ 48 * (ρ * Real.log p) / p := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hlog : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ρ * Real.log p := ⟨_, rfl⟩
  rw [← hη] at hρp ⊢
  have hη0 : 0 ≤ η := by
    rw [hη]
    exact mul_nonneg hρ.le hlog
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (p : ℝ)⁻¹ := ⟨_, rfl⟩
  have hx0 : 0 < x := by
    rw [hx]
    positivity
  have hx2 : x ≤ 1 / 2 := by
    rw [hx, one_div]
    exact inv_anti₀ (by norm_num) hpr
  have hXc : (p : ℂ)⁻¹ = ((x : ℝ) : ℂ) := by
    rw [hx]
    push_cast
    rfl
  have hXc0 : ((x : ℝ) : ℂ) ≠ 0 := by
    rw [← hXc]
    exact inv_ne_zero hp0
  have hpX : (p : ℂ) = ((x : ℝ) : ℂ)⁻¹ := by
    rw [← hXc, inv_inv]
  have hnx : ‖((x : ℝ) : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0.le]
  have hdivp : ∀ c : ℝ, c / (p : ℝ) = c * x := by
    intro c
    rw [hx, div_eq_mul_inv]

  have hu : ∀ u : ℂ, ‖u‖ ≤ 8 * ρ → ‖(p : ℂ) ^ (-u) - 1‖ ≤ 16 * η := by
    intro u hu
    have h1 : ‖u‖ * Real.log p ≤ 8 * η := by
      calc ‖u‖ * Real.log p ≤ 8 * ρ * Real.log p := mul_le_mul_of_nonneg_right hu hlog
        _ = 8 * η := by rw [hη]; ring
    have := norm_cpow_neg_sub_one_le hp (u := u) (by linarith)
    linarith
  have n1 : ‖ε‖ ≤ 8 * ρ := by linarith
  have n2 : ‖ε + α‖ ≤ 8 * ρ := (norm_add_le _ _).trans (by linarith)
  have n4 : ‖ε + ν‖ ≤ 8 * ρ := (norm_add_le _ _).trans (by linarith)
  have n3 : ‖ε + ν + β‖ ≤ 8 * ρ := by
    have h1 := norm_add_le (ε + ν) β
    have h2 := norm_add_le ε ν
    linarith
  obtain ⟨d₁, hd₁⟩ : ∃ d : ℂ, d = (p : ℂ) ^ (-ε) - 1 := ⟨_, rfl⟩
  obtain ⟨d₂, hd₂⟩ : ∃ d : ℂ, d = (p : ℂ) ^ (-ε - α) - 1 := ⟨_, rfl⟩
  obtain ⟨d₃, hd₃⟩ : ∃ d : ℂ, d = (p : ℂ) ^ (-ε - ν - β) - 1 := ⟨_, rfl⟩
  obtain ⟨d₄, hd₄⟩ : ∃ d : ℂ, d = (p : ℂ) ^ (-ε - ν) - 1 := ⟨_, rfl⟩
  have b₁ : ‖d₁‖ ≤ 16 * η := by
    rw [hd₁]
    exact hu ε n1
  have b₂ : ‖d₂‖ ≤ 16 * η := by
    rw [hd₂, show -ε - α = -(ε + α) by ring]
    exact hu _ n2
  have b₃ : ‖d₃‖ ≤ 16 * η := by
    rw [hd₃, show -ε - ν - β = -(ε + ν + β) by ring]
    exact hu _ n3
  have b₄ : ‖d₄‖ ≤ 16 * η := by
    rw [hd₄, show -ε - ν = -(ε + ν) by ring]
    exact hu _ n4
  have e₁ : (p : ℂ) ^ (-ε) = 1 + d₁ := by rw [hd₁]; ring
  have e₂ : (p : ℂ) ^ (-ε - α) = 1 + d₂ := by rw [hd₂]; ring
  have e₃ : (p : ℂ) ^ (-ε - ν - β) = 1 + d₃ := by rw [hd₃]; ring
  have e₄ : (p : ℂ) ^ (-ε - ν) = 1 + d₄ := by rw [hd₄]; ring
  obtain ⟨hden, hA6, hA1, hB⟩ :=
    bounds hx0 hx2 (by linarith : 16 * η ≤ 16 / 100) b₁ b₂ b₃ b₄
  have hden0 : den x d₄ ≠ 0 := norm_pos_iff.mp hden
  have hth : thp α ν β p (1 + ε)
      = 1 - (1 - (x : ℂ) * (1 + d₁)) * (1 - (x : ℂ) * (1 + d₂)) * (1 - (x : ℂ) * (1 + d₃))
          / den x d₄ := by
    rw [thp_one_add_eq hp, e₁, e₂, e₃, e₄, hXc]
    rfl

  have hquotA : ‖(x : ℂ) * numA x d₁ d₂ d₃ d₄ / den x d₄‖ ≤ x * (6 * (16 * η)) := by
    rw [norm_div, norm_mul, hnx, div_le_iff₀ hden]
    calc x * ‖numA x d₁ d₂ d₃ d₄‖ ≤ x * (6 * (16 * η) * ‖den x d₄‖) :=
          mul_le_mul_of_nonneg_left hA6 hx0.le
      _ = x * (6 * (16 * η)) * ‖den x d₄‖ := by ring
  have hquotA1 : ‖(x : ℂ) * numA x d₁ d₂ d₃ d₄ / den x d₄‖ ≤ x := by
    rw [norm_div, norm_mul, hnx, div_le_iff₀ hden]
    exact mul_le_mul_of_nonneg_left hA1 hx0.le
  have hquotB : ‖(x : ℂ) * numB x d₁ d₂ d₃ d₄ / den x d₄‖ ≤ x * (3 * (16 * η)) := by
    rw [norm_div, norm_mul, hnx, div_le_iff₀ hden]
    calc x * ‖numB x d₁ d₂ d₃ d₄‖ ≤ x * (3 * (16 * η) * ‖den x d₄‖) :=
          mul_le_mul_of_nonneg_left hB hx0.le
      _ = x * (3 * (16 * η)) * ‖den x d₄‖ := by ring
  have hA := alg_a (x : ℂ) d₁ d₂ d₃ d₄ hden0
  have hBB := alg_b (x : ℂ) d₁ d₂ d₃ d₄ hXc0 hden0
  refine ⟨?_, ?_, ?_⟩
  · rw [hth, hXc, hA, hdivp]
    linarith
  · have e : 1 - thp α ν β p (1 + ε)
        = ((1 - x : ℝ) : ℂ) - (x : ℂ) * numA x d₁ d₂ d₃ d₄ / den x d₄ := by
      rw [← hA, hth]
      push_cast
      ring
    rw [e]
    have h1 := norm_sub_le (((1 - x : ℝ) : ℂ)) ((x : ℂ) * numA x d₁ d₂ d₃ d₄ / den x d₄)
    have h2 : ‖((1 - x : ℝ) : ℂ)‖ = 1 - x := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  · have c2 : (p : ℂ) ^ (-ε) * (p : ℂ) ^ (-α) = 1 + d₂ := by
      rw [← e₂, ← Complex.cpow_add _ _ hp0]
      congr 1
    have c3 : (p : ℂ) ^ (-ε) * (p : ℂ) ^ (-ν - β) = 1 + d₃ := by
      rw [← e₃, ← Complex.cpow_add _ _ hp0]
      congr 1
      ring
    have c4 : (p : ℂ) ^ (-ε) * (p : ℂ) ^ (-ν) = 1 + d₄ := by
      rw [← e₄, ← Complex.cpow_add _ _ hp0]
      congr 1
    have e : (p : ℂ) * thp α ν β p (1 + ε) - ((p : ℂ) ^ (-ε) * (1 + (p : ℂ) ^ (-α)
          + (p : ℂ) ^ (-ν - β) - (p : ℂ) ^ (-ν)) - 1)
        = (x : ℂ) * numB x d₁ d₂ d₃ d₄ / den x d₄ := by
      rw [← hBB, hth]
      linear_combination (1 - (1 - (x : ℂ) * (1 + d₁)) * (1 - (x : ℂ) * (1 + d₂))
        * (1 - (x : ℂ) * (1 + d₃)) / den x d₄) * hpX - c2 - c3 + c4 - e₁
    rw [e, hdivp]
    linarith

end LO

theorem norm_one_sub_thp_le {ρ : ℝ} {p : ℕ} (hp : p.Prime) (hρ : 0 < ρ)
    (hρp : ρ * Real.log p ≤ 1 / 100) {ε α ν β : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ)
    (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ) : ‖1 - thp α ν β p (1 + ε)‖ ≤ 1 :=
  (LO.core hp hρ hρp hε hα hν hβ).2.1

theorem norm_tfac_sub_one_le : ∃ C : ℝ, ∀ (ρ : ℝ) (p : ℕ), p.Prime → 0 < ρ →
    ρ * Real.log p ≤ 1 / 100 → ∀ ε α ν β : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ →
    ‖(1 - thp α ν β p (1 + ε)) * ((p : ℂ) / ((p : ℂ) - 1)) - 1‖ ≤ C * ρ * Real.log p / p := by
  refine ⟨192, ?_⟩
  intro ρ p hp hρ hρp ε α ν β hε hα hν hβ
  have h := (LO.core hp hρ hρp hε hα hν hβ).1
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (p : ℂ) - 1 ≠ 0 := by
    have : (p : ℂ) ≠ 1 := by exact_mod_cast hp.ne_one
    exact sub_ne_zero.mpr this
  have hlog : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have e : (1 - thp α ν β p (1 + ε)) * ((p : ℂ) / ((p : ℂ) - 1)) - 1
      = -(thp α ν β p (1 + ε) - (p : ℂ)⁻¹) * ((p : ℂ) / ((p : ℂ) - 1)) := by
    field_simp
    ring
  have hn : ‖(p : ℂ) / ((p : ℂ) - 1)‖ ≤ 2 := by
    have e1 : (p : ℂ) - 1 = (((p : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [norm_div, e1, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
      abs_of_nonneg (by linarith), div_le_iff₀ (by linarith)]
    linarith
  have h0 : 0 ≤ 96 * (ρ * Real.log p) / p := by positivity
  rw [e, norm_mul, norm_neg]
  calc _ ≤ 96 * (ρ * Real.log p) / p * 2 := mul_le_mul h hn (norm_nonneg _) h0
    _ = 192 * ρ * Real.log p / p := by ring

theorem norm_delta_sub_msh_le : ∃ C : ℝ, ∀ (ρ : ℝ) (p : ℕ), p.Prime → 0 < ρ →
    ρ * Real.log p ≤ 1 / 100 → ∀ ε α ν β w : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ →
    ‖w‖ ≤ ρ →
    ‖(1 - taup ε α ν β w p) - msh ε α ν β w (Real.log p)‖ ≤ C * ρ * Real.log p / p := by
  refine ⟨52, ?_⟩
  intro ρ p hp hρ hρp ε α ν β w hε hα hν hβ hw
  have h := (LO.core hp hρ hρp hε hα hν hβ).2.2
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hlog : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have hlam : ‖ε + w‖ ≤ 7 * ρ := (norm_add_le _ _).trans (by linarith)
  have hcp : ‖(p : ℂ) ^ (ε + w)‖ ≤ 27 / 25 := by
    apply LO.norm_cpow_le hp
    calc ‖ε + w‖ * Real.log p ≤ 7 * ρ * Real.log p := mul_le_mul_of_nonneg_right hlam hlog
      _ = 7 * (ρ * Real.log p) := by ring
      _ ≤ 7 / 100 := by linarith
  have e : (1 - taup ε α ν β w p) - msh ε α ν β w (Real.log p)
      = -((p : ℂ) ^ (ε + w) * ((p : ℂ) * thp α ν β p (1 + ε) - ((p : ℂ) ^ (-ε) * (1 + (p : ℂ) ^ (-α)
          + (p : ℂ) ^ (-ν - β) - (p : ℂ) ^ (-ν)) - 1))) := by
    rw [← one_sub_cpow_mul_Ep hp ε α ν β w]
    unfold taup
    rw [Complex.cpow_add _ _ hp0, Complex.cpow_one]
    ring
  have h0 : 0 ≤ 48 * (ρ * Real.log p) / p := by positivity
  rw [e, norm_neg, norm_mul]
  calc _ ≤ 27 / 25 * (48 * (ρ * Real.log p) / p) := mul_le_mul hcp h (norm_nonneg _) (by norm_num)
    _ = 27 / 25 * 48 * (ρ * Real.log p / p) := by ring
    _ ≤ 52 * (ρ * Real.log p / p) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = 52 * ρ * Real.log p / p := by ring

theorem norm_delta_le : ∃ C : ℝ, ∀ (ρ : ℝ) (p : ℕ), p.Prime → 0 < ρ →
    ρ * Real.log p ≤ 1 / 100 → ∀ ε α ν β w : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ →
    ‖w‖ ≤ ρ → ‖1 - taup ε α ν β w p‖ ≤ C * ρ * Real.log p := by
  obtain ⟨C, hC⟩ := norm_delta_sub_msh_le
  refine ⟨|C| + 20, ?_⟩
  intro ρ p hp hρ hρp ε α ν β w hε hα hν hβ hw
  have h1 := hC ρ p hp hρ hρp ε α ν β w hε hα hν hβ hw
  have hlog : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have hpr : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have h2 := norm_msh_le hρ hρp hε hα hν hβ hw (t := Real.log p) ⟨hlog, le_rfl⟩
  have hX : 0 ≤ ρ * Real.log p := mul_nonneg hρ.le hlog
  have h3 : C * ρ * Real.log p / p ≤ |C| * (ρ * Real.log p) := by
    rw [div_le_iff₀ (by linarith)]
    calc C * ρ * Real.log p = C * (ρ * Real.log p) := by ring
      _ ≤ |C| * (ρ * Real.log p) := mul_le_mul_of_nonneg_right (le_abs_self C) hX
      _ = |C| * (ρ * Real.log p) * 1 := by ring
      _ ≤ |C| * (ρ * Real.log p) * p :=
          mul_le_mul_of_nonneg_left hpr (mul_nonneg (abs_nonneg C) hX)
  have h4 : 1 - taup ε α ν β w p
      = ((1 - taup ε α ν β w p) - msh ε α ν β w (Real.log p)) + msh ε α ν β w (Real.log p) := by
    ring
  rw [h4]
  have h5 := norm_add_le ((1 - taup ε α ν β w p) - msh ε α ν β w (Real.log p))
    (msh ε α ν β w (Real.log p))
  calc _ ≤ |C| * (ρ * Real.log p) + 20 * ρ * Real.log p := by linarith
    _ = (|C| + 20) * ρ * Real.log p := by ring

theorem norm_dp_sub_le : ∃ C : ℝ, ∀ (ρ : ℝ) (p : ℕ), p.Prime → 0 < ρ →
    ρ * Real.log p ≤ 1 / 100 → ∀ ε α ν β w : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ →
    ‖w‖ ≤ ρ →
    ‖(1 - taup ε α ν β w p) / ((p : ℂ) - 1) - msh ε α ν β w (Real.log p) / (p : ℂ)‖
      ≤ C * ρ * Real.log p / (p : ℝ) ^ 2 := by
  obtain ⟨C, hC⟩ := norm_delta_sub_msh_le
  refine ⟨2 * (|C| + 20), ?_⟩
  intro ρ p hp hρ hρp ε α ν β w hε hα hν hβ hw
  have h1 := hC ρ p hp hρ hρp ε α ν β w hε hα hν hβ hw
  have hlog : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0r : (0 : ℝ) < p := by linarith
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp1 : (p : ℂ) - 1 ≠ 0 := by
    have : (p : ℂ) ≠ 1 := by exact_mod_cast hp.ne_one
    exact sub_ne_zero.mpr this
  have h2 := norm_msh_le hρ hρp hε hα hν hβ hw (t := Real.log p) ⟨hlog, le_rfl⟩
  have hX : 0 ≤ ρ * Real.log p := mul_nonneg hρ.le hlog
  have hnp1 : ‖(p : ℂ) - 1‖ = (p : ℝ) - 1 := by
    have e1 : (p : ℂ) - 1 = (((p : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [e1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have e : (1 - taup ε α ν β w p) / ((p : ℂ) - 1) - msh ε α ν β w (Real.log p) / (p : ℂ)
      = ((1 - taup ε α ν β w p) - msh ε α ν β w (Real.log p)) / ((p : ℂ) - 1)
        + msh ε α ν β w (Real.log p) / ((p : ℂ) * ((p : ℂ) - 1)) := by
    field_simp
    ring
  rw [e]
  have h3 := norm_add_le (((1 - taup ε α ν β w p) - msh ε α ν β w (Real.log p)) / ((p : ℂ) - 1))
    (msh ε α ν β w (Real.log p) / ((p : ℂ) * ((p : ℂ) - 1)))
  have hC1 : C * ρ * Real.log p / p ≤ |C| * (ρ * Real.log p) / p := by
    apply div_le_div_of_nonneg_right _ hp0r.le
    calc C * ρ * Real.log p = C * (ρ * Real.log p) := by ring
      _ ≤ |C| * (ρ * Real.log p) := mul_le_mul_of_nonneg_right (le_abs_self C) hX
  have hpp : (p : ℝ) ^ 2 ≤ 2 * ((p : ℝ) * ((p : ℝ) - 1)) := by nlinarith
  have hpp0 : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
  have t1 : ‖((1 - taup ε α ν β w p) - msh ε α ν β w (Real.log p)) / ((p : ℂ) - 1)‖
      ≤ |C| * (ρ * Real.log p) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [norm_div, hnp1, div_le_div_iff₀ (by linarith) hpp0]
    have := mul_le_mul_of_nonneg_right (h1.trans hC1) (by nlinarith : (0 : ℝ) ≤ (p : ℝ) * ((p : ℝ) - 1))
    calc _ ≤ |C| * (ρ * Real.log p) / p * ((p : ℝ) * ((p : ℝ) - 1)) := this
      _ = |C| * (ρ * Real.log p) * ((p : ℝ) - 1) := by field_simp
  have t2 : ‖msh ε α ν β w (Real.log p) / ((p : ℂ) * ((p : ℂ) - 1))‖
      ≤ 20 * (ρ * Real.log p) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [norm_div, norm_mul, hnp1, Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ hpp0.le
    linarith
  have hK : 0 ≤ (|C| + 20) * (ρ * Real.log p) := by positivity
  calc _ ≤ (|C| + 20) * (ρ * Real.log p) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        rw [add_mul, add_div]
        linarith
    _ ≤ (|C| + 20) * (ρ * Real.log p) / ((p : ℝ) ^ 2 / 2) :=
        div_le_div_of_nonneg_left hK (by positivity) (by linarith)
    _ = 2 * (|C| + 20) * ρ * Real.log p / (p : ℝ) ^ 2 := by
        field_simp

end BHB.MTP
end
end Src_BHB_MainTP_Local

section Src_BHB_MainTP_Cplx

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

noncomputable section

namespace BHB.MTP

open BHB.MT

namespace CX

theorem norm_le_two_mul {z : ℂ} {E : ℝ} (hre : |Complex.reCLM z| ≤ E) (him : |Complex.imCLM z| ≤ E) :
    ‖z‖ ≤ 2 * E := by
  rw [Complex.reCLM_apply] at hre
  rw [Complex.imCLM_apply] at him
  linarith [Complex.norm_le_abs_re_add_abs_im z]

theorem abs_reCLM_le (z : ℂ) : |Complex.reCLM z| ≤ ‖z‖ := by
  rw [Complex.reCLM_apply]
  exact Complex.abs_re_le_norm z

theorem abs_imCLM_le (z : ℂ) : |Complex.imCLM z| ≤ ‖z‖ := by
  rw [Complex.imCLM_apply]
  exact Complex.abs_im_le_norm z

theorem map_ofReal_mul (L : ℂ →L[ℝ] ℝ) (r : ℝ) (z : ℂ) : L ((r : ℂ) * z) = r * L z := by
  rw [← Complex.real_smul, map_smul, smul_eq_mul]

theorem map_mul_ofReal (L : ℂ →L[ℝ] ℝ) (z : ℂ) (r : ℝ) : L (z * (r : ℂ)) = L z * r := by
  rw [mul_comm, map_ofReal_mul, mul_comm]

theorem contDiff_comp (L : ℂ →L[ℝ] ℝ) {G : ℝ → ℂ} {n : ℕ} (hG : ContDiff ℝ n G) :
    ContDiff ℝ n (fun v => L (G v)) :=
  L.contDiff.comp hG

theorem deriv_comp (L : ℂ →L[ℝ] ℝ) {G : ℝ → ℂ} (hG : Differentiable ℝ G) (v : ℝ) :
    deriv (fun v => L (G v)) v = L (deriv G v) :=
  (L.hasFDerivAt.comp_hasDerivAt v (hG v).hasDerivAt).deriv

theorem log_mem_Icc {V : ℝ} {k : ℕ} (hk : k ∈ Finset.Icc 1 ⌊Real.exp V⌋₊) :
    Real.log k ∈ Set.Icc 0 V := by
  rw [Finset.mem_Icc] at hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk.1
  have hkV : (k : ℝ) ≤ Real.exp V := (Nat.le_floor_iff (Real.exp_pos V).le).mp hk.2
  exact ⟨Real.log_natCast_nonneg k, (Real.log_le_iff_le_exp hk0).mpr hkV⟩

theorem integral_abs_le {g : ℝ → ℝ} (hg : Continuous g) {V M : ℝ} (hV : 0 ≤ V)
    (h : ∀ s ∈ Set.Icc 0 V, |g s| ≤ M) : ∫ s in (0 : ℝ)..V, |g s| ≤ V * M := by
  have h1 := intervalIntegral.integral_mono_on (f := fun s => |g s|) (g := fun _ => M) hV
    (hg.abs.intervalIntegrable 0 V)
    (intervalIntegrable_const : IntervalIntegrable (fun _ => M) volume 0 V) h
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
  exact h1

theorem clm_C1 {c : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ G : ℝ → ℝ, ContDiff ℝ 1 G → ∀ V : ℝ, 0 ≤ V →
      |∑ k ∈ Finset.Icc 1 ⌊Real.exp V⌋₊, c k * G (Real.log k) - ∫ s in (0 : ℝ)..V, G s|
        ≤ A * (|G V| + ∫ s in (0 : ℝ)..V, |deriv G s|))
    (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, |L z| ≤ ‖z‖)
    {G : ℝ → ℂ} (hG : ContDiff ℝ 1 G) {V : ℝ} (hV : 0 ≤ V) {M₀ M₁ : ℝ}
    (h0 : ∀ s ∈ Set.Icc 0 V, ‖G s‖ ≤ M₀) (h1 : ∀ s ∈ Set.Icc 0 V, ‖deriv G s‖ ≤ M₁) :
    |L (∑ k ∈ Finset.Icc 1 ⌊Real.exp V⌋₊, ((c k : ℝ) : ℂ) * G (Real.log k)
        - ∫ s in (0 : ℝ)..V, G s)| ≤ A * (M₀ + V * M₁) := by
  have hLG : ContDiff ℝ 1 (fun v => L (G v)) := contDiff_comp L hG
  have hGd : Differentiable ℝ G := hG.differentiable one_ne_zero
  have hsum : L (∑ k ∈ Finset.Icc 1 ⌊Real.exp V⌋₊, ((c k : ℝ) : ℂ) * G (Real.log k)
        - ∫ s in (0 : ℝ)..V, G s)
      = ∑ k ∈ Finset.Icc 1 ⌊Real.exp V⌋₊, c k * L (G (Real.log k))
        - ∫ s in (0 : ℝ)..V, L (G s) := by
    rw [map_sub, map_sum, ← L.intervalIntegral_comp_comm (hG.continuous.intervalIntegrable 0 V)]
    congr 1
    exact Finset.sum_congr rfl fun k _ => map_ofReal_mul L _ _
  rw [hsum]
  refine (h _ hLG V hV).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hA)
  · exact (hL _).trans (h0 V ⟨hV, le_rfl⟩)
  · have hc : Continuous (deriv fun v => L (G v)) := hLG.continuous_deriv le_rfl
    refine integral_abs_le hc hV fun s hs => ?_
    rw [deriv_comp L hGd]
    exact (hL _).trans (h1 s hs)

theorem cplx_C1 {c : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ G : ℝ → ℝ, ContDiff ℝ 1 G → ∀ V : ℝ, 0 ≤ V →
      |∑ k ∈ Finset.Icc 1 ⌊Real.exp V⌋₊, c k * G (Real.log k) - ∫ s in (0 : ℝ)..V, G s|
        ≤ A * (|G V| + ∫ s in (0 : ℝ)..V, |deriv G s|))
    {G : ℝ → ℂ} (hG : ContDiff ℝ 1 G) {V : ℝ} (hV : 0 ≤ V) {M₀ M₁ : ℝ}
    (h0 : ∀ s ∈ Set.Icc 0 V, ‖G s‖ ≤ M₀) (h1 : ∀ s ∈ Set.Icc 0 V, ‖deriv G s‖ ≤ M₁) :
    ‖∑ k ∈ Finset.Icc 1 ⌊Real.exp V⌋₊, ((c k : ℝ) : ℂ) * G (Real.log k)
        - ∫ s in (0 : ℝ)..V, G s‖ ≤ 2 * A * (M₀ + V * M₁) := by
  rw [mul_assoc]
  exact norm_le_two_mul (clm_C1 hA h _ abs_reCLM_le hG hV h0 h1)
    (clm_C1 hA h _ abs_imCLM_le hG hV h0 h1)

theorem clm_mobius_moment {C₀ : ℝ} (hM : MobiusHyp C₀) (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, |L z| ≤ ‖z‖)
    {d : ℕ} (hd : 1 ≤ d) {z : ℝ} (hz : 1 ≤ z) {G : ℝ → ℂ} (hG : ContDiff ℝ 2 G) {B : ℝ}
    (hB : ∀ v ∈ Set.Icc 0 (Real.log z), ‖deriv (deriv G) v‖ ≤ B) :
    |L (∑ n ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun n => Nat.Coprime n d),
            (((μ n : ℝ) / n : ℝ) : ℂ) * G (Real.log n)
          - (-(deriv G 0) * (((d : ℝ) / φ d : ℝ) : ℂ) + G (Real.log z) * ((Mcop d z : ℝ) : ℂ)))|
      ≤ 1024 * C₀ * mobiusF (1 / 32) d * (‖deriv G 0‖ * z ^ (-(1 / 32) : ℝ) + B) := by
  have hLG : ContDiff ℝ 2 (fun v => L (G v)) := contDiff_comp L hG
  have hGd : Differentiable ℝ G := hG.differentiable two_ne_zero
  have hGd2 : Differentiable ℝ (deriv G) := hG.differentiable_deriv_two
  have hd1 : deriv (fun v => L (G v)) = fun v => L (deriv G v) := funext (deriv_comp L hGd)
  have hd2 : ∀ v, deriv (deriv fun v => L (G v)) v = L (deriv (deriv G) v) := fun v => by
    rw [hd1]
    exact deriv_comp L hGd2 v
  have hsum : L (∑ n ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun n => Nat.Coprime n d),
            (((μ n : ℝ) / n : ℝ) : ℂ) * G (Real.log n)
          - (-(deriv G 0) * (((d : ℝ) / φ d : ℝ) : ℂ) + G (Real.log z) * ((Mcop d z : ℝ) : ℂ)))
      = ∑ n ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun n => Nat.Coprime n d),
            (μ n : ℝ) / n * L (G (Real.log n))
          - (-(deriv (fun v => L (G v)) 0) * ((d : ℝ) / φ d) + L (G (Real.log z)) * Mcop d z) := by
    rw [map_sub, map_sum, map_add, map_mul_ofReal, map_mul_ofReal, map_neg, hd1]
    congr 1
    exact Finset.sum_congr rfl fun n _ => map_ofReal_mul L _ _
  rw [hsum]
  have hC₀ : 0 < C₀ := hM.1
  have hF : 0 < mobiusF (1 / 32) d := mobiusF_pos (by norm_num) d
  have hz0 : 0 < z := by linarith
  have hzp : 0 ≤ z ^ (-(1 / 32) : ℝ) := Real.rpow_nonneg hz0.le _
  refine (MO.mobius_moment_explicit hM hd hz hLG (B := B) fun v hv => ?_).trans ?_
  · rw [hd2]
    exact (hL _).trans (hB v hv)
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : |deriv (fun v => L (G v)) 0| ≤ ‖deriv G 0‖ := by
      rw [hd1]
      exact hL _
    linarith [mul_le_mul_of_nonneg_right h1 hzp]

theorem cw_nonneg (k : ℕ) : 0 ≤ (μ k : ℝ) ^ 2 / φ k := by positivity

theorem vonMangoldt_div_le {n : ℕ} (hn : ¬ n.Prime) : Λ n / n ≤ Λ n * Real.log n / n := by
  have hΛ : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · have h0 : Λ n = 0 := by
      obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      · simp
      · simp
      · exact absurd Nat.prime_two hn
    rw [h0]
    simp
  · have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast h3
    have hlog : 1 ≤ Real.log n := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hmul : Λ n ≤ Λ n * Real.log n := le_mul_of_one_le_right hΛ hlog
    exact div_le_div_of_nonneg_right hmul (by positivity)

theorem sum_not_prime_div_le (N : ℕ) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), Λ n / n ≤ PR.Ccorr :=
  (Finset.sum_le_sum fun _ hn => vonMangoldt_div_le (Finset.mem_filter.mp hn).2).trans
    (PR.sum_not_prime_le N)

end CX

theorem mobius_moment_cplx {C₀ : ℝ} (hM : MobiusHyp C₀) : ∃ A : ℝ, 0 ≤ A ∧ ∀ d : ℕ, 1 ≤ d →
    ∀ z : ℝ, 1 ≤ z → ∀ G : ℝ → ℂ, ContDiff ℝ 2 G → ∀ B : ℝ,
      (∀ v ∈ Set.Icc 0 (Real.log z), ‖deriv (deriv G) v‖ ≤ B) →
      ‖∑ n ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun n => Nat.Coprime n d),
            (((μ n : ℝ) / n : ℝ) : ℂ) * G (Real.log n)
          - (-(deriv G 0) * (((d : ℝ) / φ d : ℝ) : ℂ) + G (Real.log z) * ((Mcop d z : ℝ) : ℂ))‖
        ≤ A * mobiusF (1 / 32) d * (‖deriv G 0‖ * z ^ (-(1 / 32) : ℝ) + B) := by
  have hC₀ : 0 < C₀ := hM.1
  refine ⟨2 * (1024 * C₀), by positivity, fun d hd z hz G hG B hB => ?_⟩
  have h := CX.norm_le_two_mul
    (CX.clm_mobius_moment hM Complex.reCLM CX.abs_reCLM_le hd hz hG hB)
    (CX.clm_mobius_moment hM Complex.imCLM CX.abs_imCLM_le hd hz hG hB)
  calc _ ≤ 2 * (1024 * C₀ * mobiusF (1 / 32) d * (‖deriv G 0‖ * z ^ (-(1 / 32) : ℝ) + B)) := h
    _ = 2 * (1024 * C₀) * mobiusF (1 / 32) d * (‖deriv G 0‖ * z ^ (-(1 / 32) : ℝ) + B) := by ring

theorem sum_sqfree_C1_cplx : ∃ A : ℝ, 0 ≤ A ∧ ∀ G : ℝ → ℂ, ContDiff ℝ 1 G → ∀ V : ℝ, 0 ≤ V →
    ∀ M₀ M₁ : ℝ, (∀ s ∈ Set.Icc 0 V, ‖G s‖ ≤ M₀) → (∀ s ∈ Set.Icc 0 V, ‖deriv G s‖ ≤ M₁) →
    ‖∑ k ∈ Finset.Icc 1 ⌊Real.exp V⌋₊, (((μ k : ℝ) ^ 2 / φ k : ℝ) : ℂ) * G (Real.log k)
        - ∫ s in (0 : ℝ)..V, G s‖ ≤ A * (M₀ + V * M₁) := by
  obtain ⟨A, hA0, hA⟩ := sum_sqfree_C1
  exact ⟨2 * A, by positivity, fun G hG V hV M₀ M₁ h0 h1 =>
    CX.cplx_C1 (c := fun k => (μ k : ℝ) ^ 2 / φ k) hA0 hA hG hV h0 h1⟩

theorem norm_sum_sqfree_coprime_le : ∃ A : ℝ, 0 ≤ A ∧ ∀ (d : ℕ) (G : ℝ → ℂ) (V : ℝ), 0 ≤ V →
    ∀ M₀ : ℝ, (∀ s ∈ Set.Icc 0 V, ‖G s‖ ≤ M₀) →
    ‖∑ k ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter (fun k => Nat.Coprime k d),
        (((μ k : ℝ) ^ 2 / φ k : ℝ) : ℂ) * G (Real.log k)‖ ≤ A * (1 + V) * M₀ := by
  obtain ⟨A, hA0, hA⟩ := sum_sqfree_coprime_le
  refine ⟨A, hA0, fun d G V hV M₀ h0 => ?_⟩
  have hM₀ : 0 ≤ M₀ := (norm_nonneg _).trans (h0 0 ⟨le_rfl, hV⟩)
  have h1 := hA d (Real.exp V) (Real.one_le_exp hV)
  rw [Real.log_exp] at h1
  calc ‖∑ k ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter (fun k => Nat.Coprime k d),
          (((μ k : ℝ) ^ 2 / φ k : ℝ) : ℂ) * G (Real.log k)‖
      ≤ ∑ k ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter (fun k => Nat.Coprime k d),
          ‖(((μ k : ℝ) ^ 2 / φ k : ℝ) : ℂ) * G (Real.log k)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter (fun k => Nat.Coprime k d),
          (μ k : ℝ) ^ 2 / φ k * M₀ := Finset.sum_le_sum fun k hk => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (CX.cw_nonneg k)]
        exact mul_le_mul_of_nonneg_left (h0 _ (CX.log_mem_Icc (Finset.mem_filter.mp hk).1))
          (CX.cw_nonneg k)
    _ = (∑ k ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter (fun k => Nat.Coprime k d),
          (μ k : ℝ) ^ 2 / φ k) * M₀ := by rw [Finset.sum_mul]
    _ ≤ A * (1 + V) * M₀ := mul_le_mul_of_nonneg_right h1 hM₀

theorem sum_prime_log_div_C1_cplx : ∃ A : ℝ, 0 ≤ A ∧ ∀ G : ℝ → ℂ, ContDiff ℝ 1 G → ∀ V : ℝ,
    0 ≤ V → ∀ M₀ M₁ : ℝ, (∀ s ∈ Set.Icc 0 V, ‖G s‖ ≤ M₀) →
    (∀ s ∈ Set.Icc 0 V, ‖deriv G s‖ ≤ M₁) →
    ‖∑ p ∈ (Finset.Icc 1 ⌊Real.exp V⌋₊).filter Nat.Prime,
          ((Real.log p / p : ℝ) : ℂ) * G (Real.log p)
        - ∫ s in (0 : ℝ)..V, G s‖ ≤ A * (M₀ + V * M₁) := by
  obtain ⟨A, hA0, hA⟩ := sum_vonMangoldt_div_C1
  have hCc : 0 ≤ PR.Ccorr := PR.Ccorr_nonneg
  refine ⟨2 * A + PR.Ccorr, by positivity, fun G hG V hV M₀ M₁ h0 h1 => ?_⟩
  have hM₀ : 0 ≤ M₀ := (norm_nonneg _).trans (h0 0 ⟨le_rfl, hV⟩)
  have hM₁ : 0 ≤ M₁ := (norm_nonneg _).trans (h1 0 ⟨le_rfl, hV⟩)
  have hall := CX.cplx_C1 (c := fun n => Λ n / n) hA0 hA hG hV h0 h1
  set N := ⌊Real.exp V⌋₊ with hN

  have hprime : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ((Real.log p / p : ℝ) : ℂ) * G (Real.log p)
      = ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ((Λ p / p : ℝ) : ℂ) * G (Real.log p) :=
    Finset.sum_congr rfl fun p hp => by
      rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Nat.Prime
    (fun n => ((Λ n / n : ℝ) : ℂ) * G (Real.log n))

  have hrest : ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime),
      ((Λ n / n : ℝ) : ℂ) * G (Real.log n)‖ ≤ PR.Ccorr * M₀ := by
    calc ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime),
          ((Λ n / n : ℝ) : ℂ) * G (Real.log n)‖
        ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime),
          ‖((Λ n / n : ℝ) : ℂ) * G (Real.log n)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), Λ n / n * M₀ :=
          Finset.sum_le_sum fun n hn => by
            have hΛ : 0 ≤ Λ n / n := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hΛ]
            exact mul_le_mul_of_nonneg_left (h0 _ (CX.log_mem_Icc (Finset.mem_filter.mp hn).1)) hΛ
      _ = (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), Λ n / n) * M₀ := by
          rw [Finset.sum_mul]
      _ ≤ PR.Ccorr * M₀ := mul_le_mul_of_nonneg_right (CX.sum_not_prime_div_le N) hM₀
  have heq : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ((Real.log p / p : ℝ) : ℂ) * G (Real.log p)
        - ∫ s in (0 : ℝ)..V, G s
      = (∑ n ∈ Finset.Icc 1 N, ((Λ n / n : ℝ) : ℂ) * G (Real.log n) - ∫ s in (0 : ℝ)..V, G s)
        - ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime),
            ((Λ n / n : ℝ) : ℂ) * G (Real.log n) := by
    rw [hprime, ← hsplit]
    ring
  rw [heq]
  have hVM : 0 ≤ V * M₁ := mul_nonneg hV hM₁
  calc _ ≤ 2 * A * (M₀ + V * M₁) + PR.Ccorr * M₀ := (norm_sub_le _ _).trans (add_le_add hall hrest)
    _ ≤ (2 * A + PR.Ccorr) * (M₀ + V * M₁) := by nlinarith [mul_nonneg hCc hVM]

theorem sum_prime_log_div_le : ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, 1 ≤ x →
    ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log p / p ≤ Real.log x + A := by
  refine ⟨Real.log 4 + 4, by linarith [PR.one_le_K], fun x hx => ?_⟩
  have h1 := (abs_le.mp (mertens_Icc hx)).2
  have h2 : ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log p / p
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / n := by
    calc ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log p / p
        = ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Λ p / p :=
          Finset.sum_congr rfl fun p hp => by
            rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ =>
            div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  linarith

theorem sum_prime_log_sq_div_le : ∃ A : ℝ, 0 ≤ A ∧ ∀ N : ℕ,
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p ^ 2 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ A := by
  refine ⟨PR.Ccorr, PR.Ccorr_nonneg, fun N => ?_⟩
  refine (Finset.sum_le_sum fun p hp => ?_).trans (PR.sum_prime_log_sq_corr_aux N)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have h : Real.log p ^ 2 / ((p : ℝ) * ((p : ℝ) - 1))
      = Real.log p ^ 2 * ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2) := by
    field_simp
  rw [h]
  have hden : (0 : ℝ) ≤ (p : ℝ) * ((p : ℝ) - 1) ^ 2 := by positivity
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hden
  linarith

end BHB.MTP
end
end Src_BHB_MainTP_Cplx
