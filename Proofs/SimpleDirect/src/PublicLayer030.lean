/- Public analytic layer from Kristian Muri Knausgård's Lean development "A formal proof, assuming the
   Riemann hypothesis, that at least 85.669% of the zeros of the Riemann zeta function are distinct"
   (28 November 2026, Apache-2.0), split by source section into modules for separate compilation.
   NOTICE.md reproduces the original notice and credits and records the one modified line.
   Redistributed by Michael Devine, mike@circumjovial.com, https://circumjovial.com
   SPDX-License-Identifier: Apache-2.0 -/
import PublicLayer029
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section Src_LowBand_Reduction

noncomputable section
open Complex Filter BHB BHB.Red
open scoped BigOperators ArithmeticFunction Real

namespace LowBand

theorem eventually_rpow_log_le {a c : ℝ} (hac : a < c) (b : ℕ) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, T ^ a * Real.log T ^ b ≤ T ^ c := by
  obtain ⟨T₀, h⟩ := BHB.Red.eventually_power_le (a := 1 + a - c) (by linarith) b 1 (δ := 1) one_pos
  refine ⟨max T₀ 1, fun T hT => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hT)
  have h1 := h T (le_trans (le_max_left _ _) hT)
  have hTc : 0 < T ^ (c - 1) := Real.rpow_pos_of_pos hT0 _
  have h2 := mul_le_mul_of_nonneg_right h1 hTc.le
  have e1 : T ^ (1 + a - c) * T ^ (c - 1) = T ^ a := by
    rw [← Real.rpow_add hT0]; congr 1; ring
  have e2 : T ^ (1:ℝ) * T ^ (c - 1) = T ^ c := by
    rw [← Real.rpow_add hT0]; congr 1; ring
  rw [Real.rpow_one] at e2
  calc T ^ a * Real.log T ^ b = (1 * T ^ (1 + a - c) * Real.log T ^ b) * T ^ (c - 1) := by
        rw [← e1]; ring
    _ ≤ (1 * T) * T ^ (c - 1) := h2
    _ = T ^ c := by rw [one_mul, e2]

theorem norm_six_le (a b c d e f : ℂ) :
    ‖-a - b + c + d + e + f‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by
  calc ‖-a - b + c + d + e + f‖ ≤ ‖-a - b + c + d + e‖ + ‖f‖ := norm_add_le _ _
    _ ≤ ‖-a - b + c + d‖ + ‖e‖ + ‖f‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖-a - b + c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖-a - b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by
        gcongr; exact (norm_sub_le _ _).trans (by rw [norm_neg])

theorem mul_le_abs_mul {C X Y : ℝ} (hX : 0 ≤ X) (hXY : X ≤ Y) : C * X ≤ |C| * Y :=
  (mul_le_mul_of_nonneg_right (le_abs_self C) hX).trans
    (mul_le_mul_of_nonneg_left hXY (abs_nonneg C))

end LowBand
end
end Src_LowBand_Reduction

section Src_LowBand_Arith

noncomputable section
open Complex Filter BHB BHB.Red
open scoped BigOperators ArithmeticFunction Real

namespace LowBand

variable (D : Data)

namespace ArithAux

theorem v_eq_zero_of_not_mem' (D : Data) {T : ℝ} {n : ℕ} (hn : n ∉ primeSet D.s₀ T) : D.v T n = 0 := by
  unfold Data.v
  rw [if_neg hn]

theorem v_zero (D : Data) (T : ℝ) : D.v T 0 = 0 := by
  refine v_eq_zero_of_not_mem' D ?_
  intro h
  unfold primeSet at h
  exact Nat.not_prime_zero (Finset.mem_filter.mp h).2

theorem le_of_mem_S (D : Data) {T : ℝ} {n : ℕ} (hn : n ∈ primeSet D.s₀ T) :
    1 ≤ n ∧ (n : ℝ) ≤ T ^ D.s₀ := by
  unfold primeSet at hn
  exact BHB.Arith.Asm.mem_Krange (Finset.mem_filter.mp hn).1

theorem v_eq_zero_of_gt (D : Data) {T : ℝ} (hT : 1 < T) {n : ℕ} (hn : T ^ D.θs < (n : ℝ)) :
    D.v T n = 0 := by
  refine v_eq_zero_of_not_mem' D ?_
  intro hmem
  have h1 := (le_of_mem_S D hmem).2
  have hθ : D.s₀ ≤ D.θs := le_max_right _ _
  have h2 : T ^ D.s₀ ≤ T ^ D.θs := Real.rpow_le_rpow_of_exponent_le hT.le hθ
  linarith

theorem one_le_log {T : ℝ} (hT : 3 ≤ T) : 1 ≤ Real.log T := by
  have he : Real.exp 1 ≤ T := by
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  have := Real.log_le_log (Real.exp_pos 1) he
  rwa [Real.log_exp] at this

theorem acoefV_eq {k p : ℕ} (hk : (k : ℝ) ≠ 0) (hp : (p : ℝ) ≠ 0) (M : ℕ) :
    acoefV k p M = (∑ e ∈ M.divisors, BHB.Arith.vm 1 e)
      + (Real.log p - Real.log k) * ∑ e ∈ M.divisors, BHB.Arith.vm 0 e := by
  unfold acoefV BHB.Arith.vm
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hn).ne'
  rw [Real.log_div (mul_ne_zero hn0 hp) hk, Real.log_mul hn0 hp]
  ring

theorem seqA_zero_eq (F : ℕ → ℝ) (j u : ℕ) :
    BHB.Arith.seqA F [0] j u = ∑ d ∈ u.divisors, F d * ∑ e ∈ (u / d).divisors, BHB.Arith.vm j e := by
  rw [BHB.Arith.Asm.seqA_one, BHB.Arith.Asm.dconv_eq_sum_divisors']
  simp only [BHB.Arith.Asm.dconv_lg_zero]

theorem sum_lin (s : Finset ℕ) (a b c : ℕ → ℝ) (m x y : ℝ) :
    m * (∑ d ∈ s, a d + x * ∑ d ∈ s, b d - y * ∑ d ∈ s, c d)
      = ∑ d ∈ s, m * (a d + x * b d - y * c d) := by
  simp only [mul_add, mul_sub, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem AV_eq_sum_divisors (D : Data) (T : ℝ) (k u : ℕ) :
    AV D T k u = ∑ d ∈ u.divisors, D.v T d * acoefV k d (u / d) := by
  unfold AV
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · rw [Nat.divisors_zero, Finset.sum_empty]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [if_pos (dvd_zero p), Nat.zero_div]
    unfold acoefV
    rw [Nat.divisors_zero, Finset.sum_empty, mul_zero]
  · rw [← Finset.sum_filter]
    refine Finset.sum_subset ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact Nat.mem_divisors.mpr ⟨hp.2, hu.ne'⟩
    · intro d hd hnot
      rw [v_eq_zero_of_not_mem' D, zero_mul]
      intro hS
      exact hnot (Finset.mem_filter.mpr ⟨hS, Nat.dvd_of_mem_divisors hd⟩)

theorem DB_acoefV {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) :
    BHB.Arith.DB (2 + 2) (1 * 1 + |Real.log p - Real.log k| * (1 * 1)) (acoefV k p) := by
  have h1 : BHB.Arith.DB (2 + 2) (1 * 1) (BHB.Arith.dconv (BHB.Arith.lg 0) (BHB.Arith.vm 1)) :=
    (BHB.Arith.DB_lg (by norm_num)).dconv (BHB.Arith.DB_vm le_rfl) zero_le_one zero_le_one
  have h0 : BHB.Arith.DB (2 + 2) (1 * 1) (BHB.Arith.dconv (BHB.Arith.lg 0) (BHB.Arith.vm 0)) :=
    (BHB.Arith.DB_lg (by norm_num)).dconv (BHB.Arith.DB_vm (by norm_num)) zero_le_one zero_le_one
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hfun : acoefV k p = fun M => BHB.Arith.dconv (BHB.Arith.lg 0) (BHB.Arith.vm 1) M
      + (Real.log p - Real.log k) * BHB.Arith.dconv (BHB.Arith.lg 0) (BHB.Arith.vm 0) M := by
    funext M
    rw [BHB.Arith.Asm.dconv_lg_zero, BHB.Arith.Asm.dconv_lg_zero, acoefV_eq hk0 hp0]
  rw [hfun]
  exact h1.add (h0.smul _)

theorem h_bound (w : Weight) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x : ℝ, |w.h x| ≤ C / (1 + |x|) ^ 2)
    {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) (u : ℕ) :
    |w.h (2 * π * ((u : ℝ) / k) / T)| ≤ C / (1 + (u : ℝ) / (k * T)) ^ 2 ∧
      |w.h (-(2 * π * ((u : ℝ) / k) / T))| ≤ C / (1 + (u : ℝ) / (k * T)) ^ 2 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hy0 : 0 ≤ (u : ℝ) / (k * T) := by positivity
  have hX : |2 * π * ((u : ℝ) / k) / T| = 2 * π * ((u : ℝ) / (k * T)) := by
    rw [abs_of_nonneg (by positivity)]
    ring
  have hmono : C / (1 + 2 * π * ((u : ℝ) / (k * T))) ^ 2 ≤ C / (1 + (u : ℝ) / (k * T)) ^ 2 := by
    refine div_le_div_of_nonneg_left hC0 (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 2)
    nlinarith [Real.pi_gt_three]
  have h1 := hC (-(2 * π * ((u : ℝ) / k) / T))
  have h2 := hC (2 * π * ((u : ℝ) / k) / T)
  rw [abs_neg, hX] at h1
  rw [hX] at h2
  exact ⟨h2.trans hmono, h1.trans hmono⟩

theorem wtwo_decay (w : Weight) {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) :
    ∃ CW : ℝ, ∀ u : ℕ, ‖wtwo w.h T ((u : ℝ) / k)‖ ≤ CW / (1 + (u : ℝ) / (k * T)) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := w.h_decay' 2
  refine ⟨2 * C, fun u => ?_⟩
  obtain ⟨h1, h2⟩ := h_bound w hC0 hC hT hk u
  have h3 := BHB.Arith.Asm.norm_wtwo_le_abs w.h T ((u : ℝ) / k)
  have e : 2 * C / (1 + (u : ℝ) / (k * T)) ^ 2
      = C / (1 + (u : ℝ) / (k * T)) ^ 2 + C / (1 + (u : ℝ) / (k * T)) ^ 2 := by ring
  rw [e]
  linarith

theorem norm_wmean_le (h : ℝ → ℝ) (T x r : ℝ) :
    ‖wmean h T x r‖ ≤ |r| * (|h (2 * π * x / T)| + |h (-(2 * π * x / T))|) := by
  unfold wmean
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]

theorem wmean_decay (w : Weight) {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) :
    ∃ CW : ℝ, ∀ u : ℕ, ‖wmean w.h T ((u : ℝ) / k) (rmean k u)‖ ≤ CW / (1 + (u : ℝ) / (k * T)) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := w.h_decay' 2
  refine ⟨2 * C, fun u => ?_⟩
  obtain ⟨h1, h2⟩ := h_bound w hC0 hC hT hk u
  have h3 := norm_wmean_le w.h T ((u : ℝ) / k) (rmean k u)
  have hr := BHB.Arith.Reduce.abs_rmean_le_one k u
  have hnn : 0 ≤ |w.h (2 * π * ((u : ℝ) / k) / T)| + |w.h (-(2 * π * ((u : ℝ) / k) / T))| := by
    positivity
  have h4 : |rmean k u| * (|w.h (2 * π * ((u : ℝ) / k) / T)| + |w.h (-(2 * π * ((u : ℝ) / k) / T))|)
      ≤ 1 * (|w.h (2 * π * ((u : ℝ) / k) / T)| + |w.h (-(2 * π * ((u : ℝ) / k) / T))|) :=
    mul_le_mul_of_nonneg_right hr hnn
  have e : 2 * C / (1 + (u : ℝ) / (k * T)) ^ 2
      = C / (1 + (u : ℝ) / (k * T)) ^ 2 + C / (1 + (u : ℝ) / (k * T)) ^ 2 := by ring
  rw [e]
  linarith

theorem DB_congr {s : ℕ} {B : ℝ} {a b : ℕ → ℝ} (h : BHB.Arith.DB s B a) (hab : ∀ n, a n = b n) :
    BHB.Arith.DB s B b := fun n => by rw [← hab n]; exact h n

theorem Dev_lin3 (w : Weight) {s₁ s₂ s₃ : ℕ} {B₁ B₂ B₃ : ℝ} {a b c : ℕ → ℝ} (ha : BHB.Arith.DB s₁ B₁ a)
    (hb : BHB.Arith.DB s₂ B₂ b) (hc : BHB.Arith.DB s₃ B₃ c) {k : ℕ} (hk : 1 ≤ k) {T : ℝ} (hT : 0 < T)
    {s : ℤ} (hs : s = 1 ∨ s = -1) (m x y : ℝ) :
    BHB.Arith.Dev w.h T (fun u => m * (a u + x * b u - y * c u)) k s
      = (m : ℂ) * (BHB.Arith.Dev w.h T a k s + (x : ℂ) * BHB.Arith.Dev w.h T b k s
          - (y : ℂ) * BHB.Arith.Dev w.h T c k s) := by
  have sa := BHB.Arith.Asm.summable_Dev_term w ha hk hT hs
  have sb := BHB.Arith.Asm.summable_Dev_term w hb hk hT hs
  have sc := BHB.Arith.Asm.summable_Dev_term w hc hk hT hs
  have h := ((sa.hasSum.add (sb.hasSum.mul_left (x : ℂ))).sub (sc.hasSum.mul_left (y : ℂ))).mul_left (m : ℂ)
  unfold BHB.Arith.Dev
  rw [← h.tsum_eq]
  exact tsum_congr fun u => by push_cast; ring

end ArithAux

theorem DB_F1 {Mf : ℝ} (hMf : 1 ≤ Mf) (hf : ∀ x ∈ Set.Icc (0:ℝ) 1, |D.f x| ≤ Mf) {T : ℝ} (hT : 3 ≤ T) :
    BHB.Arith.DB 1 1 (F1 D T Mf) := by
  have hT1 : (1 : ℝ) < T := by linarith
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold F1
    rw [ArithAux.v_zero, zero_div, abs_zero, BHB.Arith.dtau_zero_right, mul_zero]
  · rw [BHB.Arith.dtau_one hn.ne', mul_one, one_mul, pow_one]
    have h1 := (abs_v_le D hf hT1 n).2
    have h2 := Real.log_natCast_nonneg n
    have hMf0 : (0 : ℝ) < Mf := by linarith
    unfold F1
    rw [abs_div, abs_of_pos hMf0, div_le_iff₀ hMf0]
    nlinarith

theorem DB_F2 {Mf : ℝ} (hMf : 1 ≤ Mf) (hf : ∀ x ∈ Set.Icc (0:ℝ) 1, |D.f x| ≤ Mf) {T : ℝ} (hT : 3 ≤ T) :
    BHB.Arith.DB 1 1 (F2 D T Mf) := by
  have hT1 : (1 : ℝ) < T := by linarith
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold F2
    rw [ArithAux.v_zero, zero_mul, zero_div, abs_zero, BHB.Arith.dtau_zero_right, mul_zero]
  · rw [BHB.Arith.dtau_one hn.ne', mul_one, one_mul, pow_one]
    have h1 := (abs_v_le D hf hT1 n).2
    have h2 := Real.log_natCast_nonneg n
    have hMf0 : (0 : ℝ) < Mf := by linarith
    have hL := ArithAux.one_le_log hT
    have hpos : 0 < Mf * Real.log T := by positivity
    unfold F2
    rw [abs_div, abs_mul, abs_of_nonneg h2, abs_of_pos hpos, div_le_iff₀ hpos]
    have h3 : |D.v T n| * Real.log n ≤ Mf * Real.log n := mul_le_mul_of_nonneg_right h1 h2
    have h4 : Mf * Real.log n * 1 ≤ Mf * Real.log n * Real.log T :=
      mul_le_mul_of_nonneg_left hL (mul_nonneg hMf0.le h2)
    nlinarith

theorem AV_eq (T : ℝ) {Mf : ℝ} (hMf : Mf ≠ 0) {k : ℕ} (hk : 1 ≤ k) (hT : 1 < T) :
    (fun u => AV D T k u) = fun u => Mf * (BHB.Arith.seqA (F1 D T Mf) [0] 1 u
      + Real.log T * BHB.Arith.seqA (F2 D T Mf) [0] 0 u - Real.log k * BHB.Arith.seqA (F1 D T Mf) [0] 0 u) := by
  funext u
  have hL : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  simp only [ArithAux.seqA_zero_eq]
  rw [ArithAux.sum_lin, ArithAux.AV_eq_sum_divisors D T k u]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  rw [ArithAux.acoefV_eq hk0 hd0]
  unfold F1 F2
  field_simp
  ring

theorem reindex {T : ℝ} (hT : 1 < T) {k : ℕ} (hk : 1 ≤ k) (W : ℕ → ℂ) {CW : ℝ}
    (hW : ∀ u : ℕ, ‖W u‖ ≤ CW / (1 + (u:ℝ) / (k * T)) ^ 2) :
    ∑ p ∈ D.S T, (D.v T p : ℂ) * ∑' M : ℕ, (acoefV k p M : ℂ) * W (M * p) =
      ∑' u : ℕ, (AV D T k u : ℂ) * W u := by
  have hT0 : 0 < T := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsum : ∀ p ∈ D.S T, Summable fun u : ℕ =>
      (BHB.Arith.Asm.shiftSeq p (acoefV k p) u : ℂ) * W u := by
    intro p hp
    have hp1 := (ArithAux.le_of_mem_S D hp).1
    have hDB := BHB.Arith.Asm.DB_shiftSeq (by norm_num) (by positivity) (ArithAux.DB_acoefV hk hp1) hp1
    have hc : (0 : ℝ) < 1 / (k * T) := by positivity
    refine Summable.of_norm_bounded ((hDB.summable_decay hc).mul_left CW) fun u => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := hW u
    have e : (u : ℝ) / (k * T) = 1 / (k * T) * u := by ring
    rw [e] at h1
    calc |BHB.Arith.Asm.shiftSeq p (acoefV k p) u| * ‖W u‖
        ≤ |BHB.Arith.Asm.shiftSeq p (acoefV k p) u| * (CW / (1 + 1 / (k * T) * u) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = CW * (|BHB.Arith.Asm.shiftSeq p (acoefV k p) u| / (1 + 1 / (k * T) * u) ^ 2) := by ring
  calc ∑ p ∈ D.S T, (D.v T p : ℂ) * ∑' M : ℕ, (acoefV k p M : ℂ) * W (M * p)
      = ∑ p ∈ D.S T, ∑' u : ℕ,
          (D.v T p : ℂ) * ((BHB.Arith.Asm.shiftSeq p (acoefV k p) u : ℂ) * W u) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [BHB.Arith.Asm.tsum_shiftSeq (ArithAux.le_of_mem_S D hp).1 (acoefV k p) W, tsum_mul_left]
    _ = ∑' u : ℕ, ∑ p ∈ D.S T,
          (D.v T p : ℂ) * ((BHB.Arith.Asm.shiftSeq p (acoefV k p) u : ℂ) * W u) :=
        (Summable.tsum_finsetSum fun p hp => (hsum p hp).mul_left _).symm
    _ = ∑' u : ℕ, (AV D T k u : ℂ) * W u := by
        refine tsum_congr fun u => ?_
        unfold AV
        rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        unfold BHB.Arith.Asm.shiftSeq
        split_ifs <;> push_cast <;> ring

theorem LinVp_eq_LinV (w : Weight) {T : ℝ} (hT : 1 < T) : LinVp w D T = LinV w D T := by
  unfold LinVp LinV
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 := (BHB.Arith.Asm.mem_Krange hk).1
  obtain ⟨CW, hW⟩ := ArithAux.wtwo_decay w (by linarith : (0 : ℝ) < T) hk1
  rw [← reindex D hT hk1 _ hW, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Nat.cast_mul]
  ring

theorem MainV_eq_perp (w : Weight) {T : ℝ} (hT : 1 < T) : MainV w D T =
    ∑ p ∈ D.S T, (D.v T p : ℂ) * ∑ k ∈ Krange D.θ T, ((D.b T k / k : ℝ) : ℂ) *
      ∑' M : ℕ, (acoefV k p M : ℂ) * wmean w.h T ((M:ℝ) * p / k) (rmean k (M * p)) := by
  unfold MainV
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 := (BHB.Arith.Asm.mem_Krange hk).1
  obtain ⟨CW, hW⟩ := ArithAux.wmean_decay w (by linarith : (0 : ℝ) < T) hk1
  rw [← reindex D hT hk1 _ hW, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Nat.cast_mul]
  ring

namespace ArithAux

def E1 (w : Weight) (D : Data) (T Mf : ℝ) (k : ℕ) (s : ℤ) : ℝ :=
  ‖BHB.Arith.Dev w.h T (BHB.Arith.seqA (F1 D T Mf) [0] 1) k s‖
    + Real.log T * ‖BHB.Arith.Dev w.h T (BHB.Arith.seqA (F2 D T Mf) [0] 0) k s‖
    + Real.log T * ‖BHB.Arith.Dev w.h T (BHB.Arith.seqA (F1 D T Mf) [0] 0) k s‖

def Esum (w : Weight) (D : Data) (T Mf : ℝ) (k : ℕ) : ℝ :=
  (1 / (k : ℝ)) * (E1 w D T Mf k 1 + E1 w D T Mf k (-1))

theorem Esum_nonneg (w : Weight) (D : Data) {T : ℝ} (hT : 1 ≤ T) (Mf : ℝ) (k : ℕ) :
    0 ≤ Esum w D T Mf k := by
  have hL := Real.log_nonneg hT
  unfold Esum E1
  positivity

theorem sum_Esum (w : Weight) (D : Data) (θ T Mf : ℝ) :
    ∑ k ∈ Krange θ T, Esum w D T Mf k
      = BHB.Arith.DevSum w.h θ T (BHB.Arith.seqA (F1 D T Mf) [0] 1) 1
        + Real.log T * BHB.Arith.DevSum w.h θ T (BHB.Arith.seqA (F2 D T Mf) [0] 0) 1
        + Real.log T * BHB.Arith.DevSum w.h θ T (BHB.Arith.seqA (F1 D T Mf) [0] 0) 1
        + (BHB.Arith.DevSum w.h θ T (BHB.Arith.seqA (F1 D T Mf) [0] 1) (-1)
          + Real.log T * BHB.Arith.DevSum w.h θ T (BHB.Arith.seqA (F2 D T Mf) [0] 0) (-1)
          + Real.log T * BHB.Arith.DevSum w.h θ T (BHB.Arith.seqA (F1 D T Mf) [0] 0) (-1)) := by
  unfold BHB.Arith.DevSum
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold Esum E1
  ring

theorem norm_inner_le (w : Weight) (D : Data) {MP Mf : ℝ}
    (hMP : ∀ x ∈ Set.Icc (0:ℝ) 1, |D.P x| ≤ MP) (hMf1 : 1 ≤ Mf)
    (hMf : ∀ x ∈ Set.Icc (0:ℝ) 1, |D.f x| ≤ Mf) {T : ℝ} (hT : 3 ≤ T) {k : ℕ}
    (hk : k ∈ Krange D.θ T) :
    ‖((D.b T k / k : ℝ) : ℂ) * (∑' u : ℕ, (AV D T k u : ℂ) * wtwo w.h T ((u : ℝ) / k)
        - ∑' u : ℕ, (AV D T k u : ℂ) * wmean w.h T ((u : ℝ) / k) (rmean k u))‖
      ≤ MP * Mf * Esum w D T Mf k := by
  have hT1 : (1 : ℝ) < T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hk1 := (BHB.Arith.Asm.mem_Krange hk).1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hθ1 : D.θ ≤ 1 := by linarith [D.hθ']
  obtain ⟨hlk0, hlkT⟩ := BHB.Arith.Asm.log_le_log_T hT1.le hθ1 hk
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1.le
  have hMf0 : (0 : ℝ) < Mf := by linarith
  have hF1 := DB_F1 D hMf1 hMf hT
  have hF2 := DB_F2 D hMf1 hMf hT
  have hS1 : BHB.Arith.DB 7 1 (BHB.Arith.seqA (F1 D T Mf) [0] 1) :=
    BHB.Arith.DB_seqA hF1 (by simp) (by simp) le_rfl
  have hS2 : BHB.Arith.DB 7 1 (BHB.Arith.seqA (F2 D T Mf) [0] 0) :=
    BHB.Arith.DB_seqA hF2 (by simp) (by simp) (by norm_num)
  have hS3 : BHB.Arith.DB 7 1 (BHB.Arith.seqA (F1 D T Mf) [0] 0) :=
    BHB.Arith.DB_seqA hF1 (by simp) (by simp) (by norm_num)
  have hfun := AV_eq D T hMf0.ne' hk1 hT1
  have hDBa : BHB.Arith.DB 7 (|Mf| * (1 + |Real.log T| * 1 + |(-Real.log k)| * 1)) (AV D T k) := by
    refine DB_congr (((hS1.add (hS2.smul (Real.log T))).add (hS3.smul (-Real.log k))).smul Mf)
      fun n => ?_
    have := congrFun hfun n
    rw [this]
    ring
  have hdev : ∀ s : ℤ, s = 1 ∨ s = -1 → ‖BHB.Arith.Dev w.h T (AV D T k) k s‖ ≤ Mf * E1 w D T Mf k s := by
    intro s hs
    have e : BHB.Arith.Dev w.h T (AV D T k) k s
        = BHB.Arith.Dev w.h T (fun u => Mf * (BHB.Arith.seqA (F1 D T Mf) [0] 1 u
          + Real.log T * BHB.Arith.seqA (F2 D T Mf) [0] 0 u
          - Real.log k * BHB.Arith.seqA (F1 D T Mf) [0] 0 u)) k s := by
      rw [← hfun]
    rw [e, Dev_lin3 w hS1 hS2 hS3 hk1 hT0 hs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hMf0]
    refine mul_le_mul_of_nonneg_left ?_ hMf0.le
    unfold E1
    refine (norm_sub_le _ _).trans ?_
    refine add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) ?_
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL0]
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlk0]
      exact mul_le_mul_of_nonneg_right hlkT (norm_nonneg _)
  rw [BHB.Arith.Asm.tsum_wtwo_sub_tsum_wmean w hDBa hk1 hT0, norm_mul, Complex.norm_real,
    Real.norm_eq_abs]
  have hb : |D.b T k / k| ≤ MP * (1 / (k : ℝ)) := by
    rw [abs_div, abs_of_pos hk0, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (abs_b_le D hMP hT1 hk) (by positivity)
  have h1 := hdev 1 (Or.inl rfl)
  have h2 := hdev (-1) (Or.inr rfl)
  have h3 : ‖BHB.Arith.Dev w.h T (AV D T k) k 1 + BHB.Arith.Dev w.h T (AV D T k) k (-1)‖
      ≤ Mf * (E1 w D T Mf k 1 + E1 w D T Mf k (-1)) := by
    rw [mul_add]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  unfold Esum
  calc |D.b T k / k| * ‖BHB.Arith.Dev w.h T (AV D T k) k 1 + BHB.Arith.Dev w.h T (AV D T k) k (-1)‖
      ≤ (MP * (1 / (k : ℝ))) * (Mf * (E1 w D T Mf k 1 + E1 w D T Mf k (-1))) :=
        mul_le_mul hb h3 (norm_nonneg _) (le_trans (abs_nonneg _) hb)
    _ = MP * Mf * (1 / (k : ℝ) * (E1 w D T Mf k 1 + E1 w D T Mf k (-1))) := by ring

end ArithAux

end LowBand
end
end Src_LowBand_Arith

section Src_LowBand_SmoothAux1

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology

namespace LowBand.SmoothAux

open BHB.MT ReflectedPrincipal

def Q0 (b c s : ℝ) : ℝ := s ^ 2 / 2 + b * s + c

def P0 (b c s : ℝ) : ℝ := s ^ 2 / 2 + (b + 1) * s + (b + c)

def Mmod (b c t : ℝ) : ℝ := t * Q0 b c (Real.log t)

def Eerr (b c t : ℝ) : ℝ := partialSum kap2 t - Mmod b c t

def mom2 (F : ℝ → ℝ) : ℝ := ∫ x in Set.Ioi (0 : ℝ), F x * Real.log x ^ 2

def Gint (F : ℝ → ℝ) (b c L u : ℝ) : ℝ :=
  (L ^ 2 / 2 + (b + 1) * L + (b + c)) * F u + (L + b + 1) * (F u * Real.log u) + F u * Real.log u ^ 2 / 2

theorem kap2_zero : kap2 0 = 0 := by simp [kap2]

theorem partialSum_kap2_mono : Monotone (partialSum kap2) := by
  intro x y hxy
  unfold partialSum below
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Ioc_subset_Ioc_right (Nat.floor_le_floor hxy)) (fun i _ _ => RE.kap2_nonneg i)

theorem hasDerivAt_Mmod (b c : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (Mmod b c) (P0 b c (Real.log t)) t := by
  have hl := Real.hasDerivAt_log ht.ne'
  have h1 : HasDerivAt (fun t => Q0 b c (Real.log t)) (Real.log t * t⁻¹ + b * t⁻¹) t := by
    have h := (((hl.pow 2).div_const 2).add (hl.const_mul b)).add_const c
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have h2 := (hasDerivAt_id' t).mul h1
  refine h2.congr_deriv ?_
  unfold P0 Q0
  field_simp
  ring

theorem hasDerivAt_scale {F : ℝ → ℝ} {C₀ : ℝ} (hF : TameBy F C₀) (Y t : ℝ) :
    HasDerivAt (fun t => F (t / Y)) (deriv F (t / Y) / Y) t := by
  have hd : Differentiable ℝ F := hF.contDiff.differentiable (by norm_num)
  have h := (hd (t / Y)).hasDerivAt.comp t ((hasDerivAt_id' t).div_const Y)
  refine h.congr_deriv ?_
  ring

theorem continuous_scale_deriv {F : ℝ → ℝ} {C₀ : ℝ} (hF : TameBy F C₀) (Y : ℝ) :
    Continuous (fun t => deriv F (t / Y) / Y) :=
  ((hF.contDiff.continuous_deriv (by norm_num)).comp (continuous_id.div_const Y)).div_const Y

theorem continuousOn_Mmod (b c : ℝ) {a N : ℝ} (ha : 0 < a) :
    ContinuousOn (Mmod b c) (Set.Icc a N) := by
  intro t ht
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have hl : ContinuousAt Real.log t := Real.continuousAt_log ht0
  have : ContinuousAt (fun t => t * Q0 b c (Real.log t)) t := by
    unfold Q0
    exact continuousAt_id.mul (((hl.pow 2).div_const 2).add (continuousAt_const.mul hl) |>.add
      continuousAt_const)
  exact this.continuousWithinAt

theorem continuousOn_P0log (b c : ℝ) {a N : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t => P0 b c (Real.log t)) (Set.Icc a N) := by
  intro t ht
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have hl : ContinuousAt Real.log t := Real.continuousAt_log ht0
  have : ContinuousAt (fun t => P0 b c (Real.log t)) t := by
    unfold P0
    exact ((hl.pow 2).div_const 2).add (continuousAt_const.mul hl) |>.add continuousAt_const
  exact this.continuousWithinAt

theorem finite_identity {F : ℝ → ℝ} {C₀ : ℝ} (hF : TameBy F C₀) (b c Y : ℝ) {N : ℝ} (hN : 1 ≤ N) :
    partialSum (fun n => F (n / Y) * kap2 n) N
      = F (N / Y) * Eerr b c N + c * F (1 / Y) + (∫ t in (1 : ℝ)..N, P0 b c (Real.log t) * F (t / Y))
        - ∫ t in (1 : ℝ)..N, deriv F (t / Y) / Y * Eerr b c t := by
  have hps := partial_summation kap2 kap2_zero (w := fun t => F (t / Y))
    (w' := fun t => deriv F (t / Y) / Y) hN (fun u _ => hasDerivAt_scale hF Y u)
    (continuous_scale_deriv hF Y).continuousOn
  have huIcc : Set.uIcc (1 : ℝ) N = Set.Icc 1 N := Set.uIcc_of_le hN

  have hK2 : IntervalIntegrable (partialSum kap2) volume 1 N :=
    (partialSum_kap2_mono.monotoneOn _).intervalIntegrable
  have hwK : IntervalIntegrable (fun t => deriv F (t / Y) / Y * partialSum kap2 t) volume 1 N :=
    hK2.continuousOn_mul (continuous_scale_deriv hF Y).continuousOn
  have hMc : ContinuousOn (Mmod b c) (Set.uIcc 1 N) := by
    rw [huIcc]; exact continuousOn_Mmod b c one_pos
  have hwM : IntervalIntegrable (fun t => deriv F (t / Y) / Y * Mmod b c t) volume 1 N :=
    ((continuous_scale_deriv hF Y).continuousOn.mul hMc).intervalIntegrable
  have hwE : IntervalIntegrable (fun t => deriv F (t / Y) / Y * Eerr b c t) volume 1 N := by
    refine (hwK.sub hwM).congr ?_
    intro t _
    simp only [Eerr]
    ring
  have hsplit : (∫ t in (1 : ℝ)..N, deriv F (t / Y) / Y * partialSum kap2 t)
      = (∫ t in (1 : ℝ)..N, deriv F (t / Y) / Y * Mmod b c t)
        + ∫ t in (1 : ℝ)..N, deriv F (t / Y) / Y * Eerr b c t := by
    rw [← intervalIntegral.integral_add hwM hwE]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Eerr]
    ring

  have hP : IntervalIntegrable (fun t => P0 b c (Real.log t)) volume 1 N := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [huIcc]; exact continuousOn_P0log b c one_pos
  have hw' : IntervalIntegrable (fun t => deriv F (t / Y) / Y) volume 1 N :=
    (continuous_scale_deriv hF Y).intervalIntegrable 1 N
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 1) (b := N)
    (u := Mmod b c) (v := fun t => F (t / Y)) (u' := fun t => P0 b c (Real.log t))
    (v' := fun t => deriv F (t / Y) / Y)
    (fun x hx => by
      rw [huIcc] at hx
      exact hasDerivAt_Mmod b c (by linarith [hx.1]))
    (fun x _ => hasDerivAt_scale hF Y x) hP hw'
  have hcomm : (∫ t in (1 : ℝ)..N, deriv F (t / Y) / Y * Mmod b c t)
      = ∫ t in (1 : ℝ)..N, Mmod b c t * (deriv F (t / Y) / Y) :=
    intervalIntegral.integral_congr fun t _ => by ring
  have hM1 : Mmod b c 1 = c := by simp [Mmod, Q0]
  rw [hps, hsplit, hcomm, hibp, hM1]
  simp only [Eerr]
  ring

theorem mul_log_sq_le {v : ℝ} (h0 : 0 < v) (h1 : v ≤ 1) : v * Real.log v ^ 2 ≤ 4 := by
  set r := Real.sqrt v with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr h0
  have hr1 : r ≤ 1 := by rw [hr]; exact Real.sqrt_le_one.mpr h1
  have hrv : r ^ 2 = v := Real.sq_sqrt h0.le
  have hlog : Real.log v = 2 * Real.log r := by rw [← hrv, Real.log_pow]; norm_num
  have h := Real.abs_log_mul_self_lt r hr0 hr1
  have h2 : (Real.log r * r) ^ 2 < 1 := by
    have := sq_abs (Real.log r * r)
    nlinarith [abs_nonneg (Real.log r * r)]
  rw [hlog, ← hrv]
  nlinarith

theorem mul_abs_log_le {v : ℝ} (h0 : 0 < v) (h1 : v ≤ 1) : v * |Real.log v| ≤ 1 := by
  have h := Real.abs_log_mul_self_lt v h0 h1
  rw [abs_mul, abs_of_pos h0] at h
  linarith

theorem integrableOn_mul_log_sq {F : ℝ → ℝ} {C₀ : ℝ} (hF : TameBy F C₀) :
    IntegrableOn (fun x => F x * Real.log x ^ 2) (Set.Ioi 0) := by
  have hC := hF.nonneg
  have hi := (SM1.integrableOn_inv_pow 0).const_mul (16 * C₀)
  refine Integrable.mono' hi
    ((hF.contDiff.continuous.measurable.mul (Real.measurable_log.pow_const 2))).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
  have hx0 : (0 : ℝ) < x := hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (Real.log x))]
  simp only [zero_add]
  rcases le_or_gt x 1 with h1 | h1
  · have hFx : |F x| ≤ C₀ * x := hF.abs_le_mul hx0.le
    have h4 := mul_log_sq_le hx0 h1
    have h5 : (1 + x) ^ 2 ≤ 4 := by nlinarith
    have h6 : 4 * C₀ ≤ 16 * C₀ * (1 / (1 + x) ^ 2) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      nlinarith
    calc |F x| * Real.log x ^ 2 ≤ C₀ * x * Real.log x ^ 2 :=
          mul_le_mul_of_nonneg_right hFx (sq_nonneg _)
      _ = C₀ * (x * Real.log x ^ 2) := by ring
      _ ≤ C₀ * 4 := mul_le_mul_of_nonneg_left h4 hC
      _ ≤ 16 * C₀ * (1 / (1 + x) ^ 2) := by linarith
  · have hFx : |F x| ≤ C₀ / (1 + x) ^ 4 := hF.abs_le hx0.le
    have hl0 : 0 ≤ Real.log x := Real.log_nonneg h1.le
    have hl1 : Real.log x ≤ 1 + x := by linarith [Real.log_le_sub_one_of_pos hx0]
    have hl2 : Real.log x ^ 2 ≤ (1 + x) ^ 2 := pow_le_pow_left₀ hl0 hl1 2
    calc |F x| * Real.log x ^ 2 ≤ C₀ / (1 + x) ^ 4 * (1 + x) ^ 2 :=
          mul_le_mul hFx hl2 (sq_nonneg _) (by positivity)
      _ = C₀ * (1 / (1 + x) ^ 2) := by field_simp
      _ ≤ 16 * C₀ * (1 / (1 + x) ^ 2) := by
          have : 0 ≤ C₀ * (1 / (1 + x) ^ 2) := by positivity
          linarith

theorem Gint_eq (F : ℝ → ℝ) (b c L u : ℝ) : Gint F b c L u = P0 b c (L + Real.log u) * F u := by
  unfold Gint P0
  ring

theorem integrableOn_Gint {F : ℝ → ℝ} {C₀ : ℝ} (hF : TameBy F C₀) (b c L : ℝ) :
    IntegrableOn (Gint F b c L) (Set.Ioi 0) := by
  have h1 := hF.integrableOn.const_mul (L ^ 2 / 2 + (b + 1) * L + (b + c))
  have h2 := hF.integrableOn_log.const_mul (L + b + 1)
  have h3 := (integrableOn_mul_log_sq hF).div_const 2
  exact (h1.add h2).add h3

theorem integral_Gint {F : ℝ → ℝ} {C₀ : ℝ} (hF : TameBy F C₀) (b c L : ℝ) :
    ∫ u in Set.Ioi (0 : ℝ), Gint F b c L u
      = (L ^ 2 / 2 + (b + 1) * L + (b + c)) * kapF F + (L + b + 1) * mom1 F + mom2 F / 2 := by
  have h1 := hF.integrableOn.const_mul (L ^ 2 / 2 + (b + 1) * L + (b + c))
  have h2 := hF.integrableOn_log.const_mul (L + b + 1)
  have h3 := (integrableOn_mul_log_sq hF).div_const 2
  have h12 : IntegrableOn (fun u => (L ^ 2 / 2 + (b + 1) * L + (b + c)) * F u
      + (L + b + 1) * (F u * Real.log u)) (Set.Ioi 0) := h1.add h2
  unfold Gint
  rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_div]
  rfl

theorem change_var (F : ℝ → ℝ) (b c : ℝ) {Y : ℝ} (hY : 0 < Y) {N : ℝ} (hN : 1 ≤ N) :
    ∫ t in (1 : ℝ)..N, P0 b c (Real.log t) * F (t / Y)
      = Y * ∫ u in (1 / Y)..(N / Y), Gint F b c (Real.log Y) u := by
  have h : (∫ t in (1 : ℝ)..N, P0 b c (Real.log t) * F (t / Y))
      = ∫ t in (1 : ℝ)..N, Gint F b c (Real.log Y) (t / Y) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hN] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    rw [Gint_eq, Real.log_div ht0.ne' hY.ne']
    ring_nf
  rw [h, intervalIntegral.integral_comp_div (fun u => Gint F b c (Real.log Y) u) hY.ne', smul_eq_mul]

theorem small_piece {F : ℝ → ℝ} {C₀ : ℝ} (hF : TameBy F C₀) (b c : ℝ) {Y : ℝ} (hY : 1 ≤ Y) :
    |∫ u in (0 : ℝ)..(1 / Y), Gint F b c (Real.log Y) u| ≤ C₀ * (2 + |b + 1| + |b + c|) / Y ^ 2 := by
  have hY0 : 0 < Y := by linarith
  have hC := hF.nonneg
  have hb : ∀ u ∈ Set.uIoc (0 : ℝ) (1 / Y),
      ‖Gint F b c (Real.log Y) u‖ ≤ C₀ * (2 + |b + 1| + |b + c|) / Y := by
    intro u hu
    rw [Set.uIoc_of_le (by positivity)] at hu
    have hu0 : 0 < u := hu.1
    have hu1 : u ≤ 1 / Y := hu.2
    set v := Y * u with hv
    have hv0 : 0 < v := by positivity
    have hv1 : v ≤ 1 := by
      rw [hv]
      calc Y * u ≤ Y * (1 / Y) := mul_le_mul_of_nonneg_left hu1 hY0.le
        _ = 1 := by field_simp
    have hs : Real.log Y + Real.log u = Real.log v := (Real.log_mul hY0.ne' hu0.ne').symm
    rw [Real.norm_eq_abs, Gint_eq, hs, abs_mul]
    have hFu : |F u| ≤ C₀ * u := hF.abs_le_mul hu0.le
    have hP : |P0 b c (Real.log v)| ≤ Real.log v ^ 2 / 2 + |b + 1| * |Real.log v| + |b + c| := by
      unfold P0
      calc |Real.log v ^ 2 / 2 + (b + 1) * Real.log v + (b + c)|
          ≤ |Real.log v ^ 2 / 2 + (b + 1) * Real.log v| + |b + c| := abs_add_le _ _
        _ ≤ |Real.log v ^ 2 / 2| + |(b + 1) * Real.log v| + |b + c| := by
            gcongr; exact abs_add_le _ _
        _ = Real.log v ^ 2 / 2 + |b + 1| * |Real.log v| + |b + c| := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.log v ^ 2 / 2)]
    have h1 := mul_log_sq_le hv0 hv1
    have h2 := mul_abs_log_le hv0 hv1
    have hu' : u = v / Y := by rw [hv]; field_simp
    calc |P0 b c (Real.log v)| * |F u|
        ≤ (Real.log v ^ 2 / 2 + |b + 1| * |Real.log v| + |b + c|) * (C₀ * u) :=
          mul_le_mul hP hFu (abs_nonneg _) (by positivity)
      _ = C₀ / Y * (v * Real.log v ^ 2 / 2 + |b + 1| * (v * |Real.log v|) + |b + c| * v) := by
          rw [hu']; field_simp
      _ ≤ C₀ / Y * (4 / 2 + |b + 1| * 1 + |b + c| * 1) := by
          gcongr
      _ = C₀ * (2 + |b + 1| + |b + c|) / Y := by ring
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 1 / Y)] at h
  refine h.trans (le_of_eq ?_)
  field_simp

theorem rpow_le_mul_one_add {t Y e : ℝ} (ht : 0 ≤ t) (hY : 0 < Y) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    t ^ e ≤ Y ^ e * (1 + t / Y) := by
  have htY : 0 ≤ t / Y := div_nonneg ht hY.le
  have e1 : t = Y * (t / Y) := by field_simp
  have h : (t / Y) ^ e ≤ 1 + t / Y := by
    rcases le_total (t / Y) 1 with h1 | h1
    · linarith [Real.rpow_le_one htY h1 he0]
    · linarith [Real.rpow_le_self_of_one_le h1 he1]
  calc t ^ e = (Y * (t / Y)) ^ e := by rw [← e1]
    _ = Y ^ e * (t / Y) ^ e := Real.mul_rpow hY.le htY
    _ ≤ Y ^ e * (1 + t / Y) := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hY.le e)

theorem error_integral {F : ℝ → ℝ} {C₀ : ℝ} (hF : TameBy F C₀) {b c D : ℝ} (hD : 0 < D)
    (hK : ∀ x : ℝ, 1 ≤ x →
      |partialSum kap2 x - x * (Real.log x ^ 2 / 2 + b * Real.log x + c)| ≤ D * x ^ (1 - 1 / 65536 : ℝ))
    {Y : ℝ} (hY : 1 ≤ Y) {N : ℝ} (hN : 1 ≤ N) :
    |∫ t in (1 : ℝ)..N, deriv F (t / Y) / Y * Eerr b c t| ≤ D * C₀ * Y ^ (1 - 1 / 65536 : ℝ) := by
  have hY0 : 0 < Y := by linarith
  have hC := hF.nonneg
  set e : ℝ := 1 - 1 / 65536 with he
  have he0 : 0 ≤ e := by norm_num [he]
  have he1 : e ≤ 1 := by norm_num [he]
  set B : ℝ := D * C₀ * Y ^ e with hB
  have hB0 : 0 ≤ B := by positivity

  have hder : ∀ t ∈ Set.uIcc (1 : ℝ) N,
      HasDerivAt (fun t => -(1 + t / Y)⁻¹) (1 / Y / (1 + t / Y) ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le hN] at ht
    have ht0 : 0 ≤ t / Y := div_nonneg (by linarith [ht.1]) hY0.le
    have h1 : HasDerivAt (fun t => 1 + t / Y) (1 / Y) t := by
      simpa using ((hasDerivAt_id' t).div_const Y).const_add 1
    have h2 := (h1.inv (by positivity)).neg
    refine h2.congr_deriv ?_
    ring
  have hcont : ContinuousOn (fun t => 1 / Y / (1 + t / Y) ^ 2) (Set.uIcc 1 N) := by
    intro t ht
    rw [Set.uIcc_of_le hN] at ht
    have ht0 : 0 ≤ t / Y := div_nonneg (by linarith [ht.1]) hY0.le
    have : (1 + t / Y) ^ 2 ≠ 0 := by positivity
    exact (continuousAt_const.div ((continuousAt_const.add (continuousAt_id.div_const Y)).pow 2)
      this).continuousWithinAt
  have hint : IntervalIntegrable (fun t => 1 / Y / (1 + t / Y) ^ 2) volume 1 N :=
    hcont.intervalIntegrable
  have hval : ∫ t in (1 : ℝ)..N, 1 / Y / (1 + t / Y) ^ 2 ≤ 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
    have h0 : 0 < 1 / Y := by positivity
    have h1 : (1 + 1 / Y)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h2 : 0 ≤ (1 + N / Y)⁻¹ := by positivity
    linarith
  have hbound : ∀ t ∈ Set.Ioc (1 : ℝ) N,
      ‖deriv F (t / Y) / Y * Eerr b c t‖ ≤ B * (1 / Y / (1 + t / Y) ^ 2) := by
    intro t ht
    have ht1 : 1 ≤ t := ht.1.le
    have ht0 : 0 < t := by linarith
    have htY : 0 ≤ t / Y := div_nonneg ht0.le hY0.le
    have hE : |Eerr b c t| ≤ D * t ^ e := by
      have := hK t ht1
      simpa [Eerr, Mmod, Q0] using this
    have hd : |deriv F (t / Y)| ≤ C₀ / (1 + t / Y) ^ 4 := hF.abs_deriv_le htY
    have hr := rpow_le_mul_one_add ht0.le hY0 he0 he1
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hY0]
    have h1 : 1 ≤ 1 + t / Y := by linarith
    calc |deriv F (t / Y)| / Y * |Eerr b c t| ≤ C₀ / (1 + t / Y) ^ 4 / Y * (D * (Y ^ e * (1 + t / Y))) :=
          mul_le_mul (div_le_div_of_nonneg_right hd hY0.le)
            (hE.trans (mul_le_mul_of_nonneg_left hr hD.le)) (abs_nonneg _) (by positivity)
      _ = B * (1 / Y / (1 + t / Y) ^ 3) := by
          rw [hB]; field_simp
      _ ≤ B * (1 / Y / (1 + t / Y) ^ 2) := by
          have h3 : (1 + t / Y) ^ 2 ≤ (1 + t / Y) ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
          gcongr
  have h := intervalIntegral.norm_integral_le_of_norm_le hN
    (Filter.Eventually.of_forall fun t ht => hbound t ht) (hint.const_mul B)
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at h
  calc |∫ t in (1 : ℝ)..N, deriv F (t / Y) / Y * Eerr b c t| ≤ B * ∫ t in (1 : ℝ)..N, 1 / Y / (1 + t / Y) ^ 2 := h
    _ ≤ B * 1 := mul_le_mul_of_nonneg_left hval hB0
    _ = D * C₀ * Y ^ (1 - 1 / 65536 : ℝ) := by rw [mul_one, hB, he]

theorem boundary_tendsto {F : ℝ → ℝ} {C₀ : ℝ} (hF : TameBy F C₀) {b c D : ℝ} (hD : 0 < D)
    (hK : ∀ x : ℝ, 1 ≤ x →
      |partialSum kap2 x - x * (Real.log x ^ 2 / 2 + b * Real.log x + c)| ≤ D * x ^ (1 - 1 / 65536 : ℝ))
    {Y : ℝ} (hY : 0 < Y) :
    Tendsto (fun N : ℕ => F ((N : ℝ) / Y) * Eerr b c N) atTop (𝓝 0) := by
  have hC := hF.nonneg
  refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (C₀ * D * Y ^ 2))
  rw [Filter.eventually_atTop]
  refine ⟨1, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hx : 0 ≤ (N : ℝ) / Y := by positivity
  have hE : |Eerr b c N| ≤ D * N := by
    have h := hK N hN1
    have h' : |Eerr b c N| ≤ D * (N : ℝ) ^ (1 - 1 / 65536 : ℝ) := by simpa [Eerr, Mmod, Q0] using h
    exact h'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hN1 (by norm_num)) hD.le)
  have hF' : |F (N / Y)| ≤ C₀ / (1 + N / Y) ^ 4 := hF.abs_le hx
  have hpow : ((N : ℝ) / Y) ^ 2 ≤ (1 + N / Y) ^ 4 := by
    have h1 : ((N : ℝ) / Y) ^ 2 ≤ (1 + N / Y) ^ 2 := pow_le_pow_left₀ hx (by linarith) 2
    have h2 : (1 + (N : ℝ) / Y) ^ 2 ≤ (1 + N / Y) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  rw [Real.norm_eq_abs, abs_mul]
  calc |F (N / Y)| * |Eerr b c N| ≤ C₀ / (1 + N / Y) ^ 4 * (D * N) :=
        mul_le_mul hF' hE (abs_nonneg _) (by positivity)
    _ ≤ C₀ / ((N : ℝ) / Y) ^ 2 * (D * N) := by
        gcongr
    _ = C₀ * D * Y ^ 2 / N := by field_simp

theorem sum_tendsto {F : ℝ → ℝ} {C₀ : ℝ} (hF : TameBy F C₀) {Y : ℝ} (hY : 0 < Y) :
    Summable (fun j : ℕ => F (j / Y) * kap2 j) ∧
    Tendsto (fun N : ℕ => partialSum (fun n => F (n / Y) * kap2 n) N) atTop
      (𝓝 (∑' j : ℕ, F (j / Y) * kap2 j)) := by
  have hu : (0 : ℝ) < 1 / Y := by positivity
  have hs0 := hF.summable_mul hu (a := kap2) (B := 1) (fun m => by rw [one_mul]; exact abs_kap2_le m)
  have hs : Summable (fun j : ℕ => F (j / Y) * kap2 j) :=
    hs0.congr (fun j => by rw [mul_one_div])
  refine ⟨hs, ?_⟩
  have h := (hs.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
  refine h.congr (fun N => ?_)
  simp only [Function.comp_apply, partialSum, below, Nat.floor_natCast]
  have e : Finset.range (N + 1) = insert 0 (Finset.Ioc 0 N) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]
    omega
  rw [e, Finset.sum_insert (by simp), kap2_zero, mul_zero, zero_add]

theorem kap2_general {F : ℝ → ℝ} {C₀ : ℝ} (hF : TameBy F C₀) {b c D : ℝ} (hD : 0 < D)
    (hK : ∀ x : ℝ, 1 ≤ x →
      |partialSum kap2 x - x * (Real.log x ^ 2 / 2 + b * Real.log x + c)| ≤ D * x ^ (1 - 1 / 65536 : ℝ))
    {Y : ℝ} (hY : 1 ≤ Y) :
    Summable (fun j : ℕ => kap2 j * F (j / Y)) ∧
    |∑' j : ℕ, kap2 j * F (j / Y) - Y * ((Real.log Y ^ 2 / 2 + (b + 1) * Real.log Y + (b + c)) * kapF F
        + (Real.log Y + b + 1) * mom1 F + mom2 F / 2)|
      ≤ (|c| * C₀ + C₀ * (2 + |b + 1| + |b + c|) + D * C₀) * Y ^ (1 - 1 / 65536 : ℝ) := by
  have hY0 : 0 < Y := by linarith
  have hC := hF.nonneg
  have hIG : IntegrableOn (Gint F b c (Real.log Y)) (Set.Ioi 0) := integrableOn_Gint hF b c _
  have hII : ∀ x : ℝ, 0 ≤ x → IntervalIntegrable (Gint F b c (Real.log Y)) volume 0 x := fun x hx =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).2 (hIG.mono_set Set.Ioc_subset_Ioi_self)
  obtain ⟨hs, hT⟩ := sum_tendsto hF hY0

  have hid : ∀ N : ℕ, 1 ≤ N →
      F ((N : ℝ) / Y) * Eerr b c N + c * F (1 / Y)
        + Y * ((∫ u in (0 : ℝ)..((N : ℝ) / Y), Gint F b c (Real.log Y) u)
          - ∫ u in (0 : ℝ)..(1 / Y), Gint F b c (Real.log Y) u)
        - partialSum (fun n => F (n / Y) * kap2 n) N
      = ∫ t in (1 : ℝ)..N, deriv F (t / Y) / Y * Eerr b c t := by
    intro N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h1 := finite_identity hF b c Y hN1
    have h2 := change_var F b c hY0 hN1
    have h3 := intervalIntegral.integral_interval_sub_left (hII ((N : ℝ) / Y) (by positivity))
      (hII (1 / Y) (by positivity))
    rw [h3]
    linarith

  have hT1 := boundary_tendsto hF hD hK hY0
  have hT2 : Tendsto (fun N : ℕ => ∫ u in (0 : ℝ)..((N : ℝ) / Y), Gint F b c (Real.log Y) u) atTop
      (𝓝 (∫ u in Set.Ioi (0 : ℝ), Gint F b c (Real.log Y) u)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hIG (tendsto_natCast_atTop_atTop.atTop_div_const hY0)
  have hT3 := ((hT1.add (tendsto_const_nhds (x := c * F (1 / Y)))).add
    ((hT2.sub (tendsto_const_nhds (x := ∫ u in (0 : ℝ)..(1 / Y), Gint F b c (Real.log Y) u))).const_mul
      Y)).sub hT
  have hJ := hT3.congr' (Filter.eventually_atTop.2 ⟨1, fun N hN => hid N hN⟩)
  have hJb := le_of_tendsto hJ.abs (Filter.eventually_atTop.2 ⟨1, fun N hN =>
    error_integral hF hD hK hY (by exact_mod_cast hN : (1 : ℝ) ≤ N)⟩)

  have hS : ∑' j : ℕ, kap2 j * F (j / Y) = ∑' j : ℕ, F (j / Y) * kap2 j := tsum_congr fun j => mul_comm _ _
  refine ⟨hs.congr fun j => mul_comm _ _, ?_⟩
  rw [hS, ← integral_Gint hF b c (Real.log Y)]
  have hF1 : |F (1 / Y)| ≤ C₀ :=
    (hF.abs_le (by positivity)).trans (SM1.div_one_add_pow_le hC (by positivity) 4)
  have hsm := small_piece hF b c hY
  have hYe : 1 ≤ Y ^ (1 - 1 / 65536 : ℝ) := Real.one_le_rpow hY (by norm_num)
  set K : ℝ := 2 + |b + 1| + |b + c| with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hsm' : Y * |∫ u in (0 : ℝ)..(1 / Y), Gint F b c (Real.log Y) u| ≤ C₀ * K := by
    calc Y * |∫ u in (0 : ℝ)..(1 / Y), Gint F b c (Real.log Y) u| ≤ Y * (C₀ * K / Y ^ 2) :=
          mul_le_mul_of_nonneg_left hsm hY0.le
      _ = C₀ * K / Y := by field_simp
      _ ≤ C₀ * K := div_le_self (by positivity) hY
  set S := ∑' j : ℕ, F (j / Y) * kap2 j
  set I0 := ∫ u in (0 : ℝ)..(1 / Y), Gint F b c (Real.log Y) u
  set Iinf := ∫ u in Set.Ioi (0 : ℝ), Gint F b c (Real.log Y) u
  set Ye := Y ^ (1 - 1 / 65536 : ℝ)
  have he : S - Y * Iinf = c * F (1 / Y) - Y * I0 - (0 + c * F (1 / Y) + Y * (Iinf - I0) - S) := by ring
  rw [he]
  have hcF : |c * F (1 / Y)| ≤ |c| * C₀ := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hF1 (abs_nonneg c)
  have hYI : |Y * I0| ≤ C₀ * K := by rw [abs_mul, abs_of_pos hY0]; exact hsm'
  calc |c * F (1 / Y) - Y * I0 - (0 + c * F (1 / Y) + Y * (Iinf - I0) - S)|
      ≤ |c * F (1 / Y)| + |Y * I0| + |0 + c * F (1 / Y) + Y * (Iinf - I0) - S| := by
        have := abs_sub (c * F (1 / Y) - Y * I0) (0 + c * F (1 / Y) + Y * (Iinf - I0) - S)
        have := abs_sub (c * F (1 / Y)) (Y * I0)
        linarith
    _ ≤ |c| * C₀ + C₀ * K + D * C₀ * Ye := by linarith
    _ ≤ (|c| * C₀ + C₀ * K + D * C₀) * Ye := by
        have h0 : 0 ≤ |c| * C₀ + C₀ * K := by positivity
        nlinarith

theorem le_absC {A C m : ℝ} (hC : 0 ≤ C) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) : A * C * m ≤ |A| * C := by
  nlinarith [mul_nonneg (sub_nonneg.2 (le_abs_self A)) (mul_nonneg hC hm0),
    mul_nonneg (mul_nonneg (abs_nonneg A) hC) (sub_nonneg.2 hm1)]

theorem Hsym_nonneg (w : BHB.Weight) (x : ℝ) : 0 ≤ Hsym w.h x :=
  add_nonneg (w.h_nonneg x) (w.h_nonneg (-x))

theorem sum_min_geom {Y : ℝ} (hY : 1 ≤ Y) {q : ℕ} (hq : 2 ≤ q) :
    Summable (fun a : ℕ => min 1 (Y / (q : ℝ) ^ (a + 1))) ∧
    ∑' a : ℕ, min 1 (Y / (q : ℝ) ^ (a + 1)) ≤ 2 * (1 + Real.log Y) := by
  have hY0 : 0 < Y := by linarith
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hr0 : (0 : ℝ) ≤ 1 / q := by positivity
  have hr1 : (1 : ℝ) / q < 1 := by rw [div_lt_one hq0]; linarith
  have hg := hasSum_geometric_of_lt_one hr0 hr1
  have hgeo : ∀ a : ℕ, Y / (q : ℝ) ^ (a + 1) = Y / q * (1 / q) ^ a := by
    intro a; rw [one_div_pow, pow_succ]; field_simp
  have hsumY : Summable (fun a : ℕ => Y / (q : ℝ) ^ (a + 1)) := by
    simpa only [hgeo] using hg.summable.mul_left (Y / q)
  have hf0 : ∀ a : ℕ, 0 ≤ min 1 (Y / (q : ℝ) ^ (a + 1)) := fun a => le_min zero_le_one (by positivity)
  have hs : Summable (fun a : ℕ => min 1 (Y / (q : ℝ) ^ (a + 1))) :=
    Summable.of_nonneg_of_le hf0 (fun a => min_le_right _ _) hsumY
  refine ⟨hs, ?_⟩
  set N : ℕ := ⌈Real.log Y / Real.log 2⌉₊ with hN
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlY : 0 ≤ Real.log Y := Real.log_nonneg hY
  have hN1 : Real.log Y / Real.log 2 ≤ N := Nat.le_ceil _
  have hN2 : (N : ℝ) < Real.log Y / Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2N : Y ≤ (2 : ℝ) ^ N := by
    rw [← Real.log_le_log_iff hY0 (by positivity), Real.log_pow]
    rw [div_le_iff₀ hl2] at hN1
    linarith
  have hlogb : Real.log Y / Real.log 2 ≤ 2 * Real.log Y := by
    rw [div_le_iff₀ hl2]; nlinarith
  rw [← hs.sum_add_tsum_nat_add N]
  have hA : ∑ i ∈ Finset.range N, min 1 (Y / (q : ℝ) ^ (i + 1)) ≤ N := by
    calc ∑ i ∈ Finset.range N, min 1 (Y / (q : ℝ) ^ (i + 1)) ≤ ∑ i ∈ Finset.range N, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => min_le_left _ _
      _ = N := by simp
  have hB : ∑' i : ℕ, min 1 (Y / (q : ℝ) ^ (i + N + 1)) ≤ 1 := by
    have hle : ∀ i : ℕ, min 1 (Y / (q : ℝ) ^ (i + N + 1)) ≤ 1 / q * (1 / q) ^ i := by
      intro i
      refine (min_le_right _ _).trans ?_
      have hqN : (2 : ℝ) ^ N ≤ (q : ℝ) ^ N := pow_le_pow_left₀ (by norm_num) hq2 N
      have e : (q : ℝ) ^ (i + N + 1) = (q : ℝ) ^ N * (q : ℝ) ^ (i + 1) := by ring
      rw [e, div_le_iff₀ (by positivity)]
      have : (1 : ℝ) / q * (1 / q) ^ i * ((q : ℝ) ^ N * (q : ℝ) ^ (i + 1)) = (q : ℝ) ^ N := by
        rw [one_div_pow, pow_succ]; field_simp
      rw [this]; linarith
    have hs2 : Summable (fun i : ℕ => 1 / (q : ℝ) * (1 / q) ^ i) := hg.summable.mul_left _
    calc ∑' i : ℕ, min 1 (Y / (q : ℝ) ^ (i + N + 1)) ≤ ∑' i : ℕ, 1 / (q : ℝ) * (1 / q) ^ i :=
          Summable.tsum_le_tsum hle ((summable_nat_add_iff N).mpr hs) hs2
      _ = 1 / (q : ℝ) * (1 - 1 / (q : ℝ))⁻¹ := by rw [tsum_mul_left, hg.tsum_eq]
      _ ≤ 1 := by
          rw [show (1 : ℝ) / q * (1 - 1 / (q : ℝ))⁻¹ = 1 / ((q : ℝ) - 1) by field_simp]
          rw [div_le_one (by linarith)]; linarith
  linarith

end LowBand.SmoothAux
end
end Src_LowBand_SmoothAux1

section Src_LowBand_Smooth

noncomputable section
open Complex Filter BHB BHB.Red
open scoped BigOperators ArithmeticFunction Real

namespace LowBand

theorem smooth_one (w : Weight) : ∃ C : ℝ, ∀ Y : ℝ, 1 ≤ Y →
    Summable (fun j : ℕ => BHB.MT.Hsym w.h (j / Y)) ∧
    |∑' j : ℕ, BHB.MT.Hsym w.h (j / Y) - w.kap1 * Y| ≤ C := by
  obtain ⟨C₀, hC₀⟩ := BHB.MT.tameBy_Hsym w
  obtain ⟨A, hA⟩ := BHB.MT.smooth_sum
  refine ⟨|A| * C₀, fun Y hY => ?_⟩
  have hY0 : 0 < Y := by linarith
  have hu : (0 : ℝ) < 1 / Y := by positivity
  have he : (fun j : ℕ => BHB.MT.Hsym w.h (j / Y)) = fun j : ℕ => BHB.MT.Hsym w.h (j * (1 / Y)) := by
    funext j; rw [mul_one_div]
  rw [he]
  refine ⟨BHB.MT.SM1.summable_scale hC₀ hu, ?_⟩
  have h := hA _ _ hC₀ (1 / Y) hu
  rw [BHB.MT.kapF_Hsym, div_div_eq_mul_div, div_one] at h
  refine h.trans (SmoothAux.le_absC hC₀.nonneg (le_min hu.le (by positivity)) ((min_le_left _ _).trans ?_))
  rw [div_le_one hY0]; exact hY

theorem smooth_log (w : Weight) : ∃ βL C : ℝ, ∀ Y : ℝ, 1 ≤ Y →
    Summable (fun j : ℕ => Real.log j * BHB.MT.Hsym w.h (j / Y)) ∧
    |∑' j : ℕ, Real.log j * BHB.MT.Hsym w.h (j / Y) - w.kap1 * Y * (Real.log Y + βL)| ≤ C * (1 + Real.log Y) := by
  obtain ⟨C₀, hC₀⟩ := BHB.MT.tameBy_Hsym w
  obtain ⟨A, hA⟩ := BHB.MT.smooth_sum_log
  have hk : 1 ≤ w.kap1 := BHB.Final.one_le_kap1 w.toHeightWeight
  refine ⟨BHB.MT.mom1 (BHB.MT.Hsym w.h) / w.kap1, |A| * C₀, fun Y hY => ?_⟩
  have hY0 : 0 < Y := by linarith
  have hu : (0 : ℝ) < 1 / Y := by positivity
  have hu1 : 1 / Y ≤ 1 := by rw [div_le_one hY0]; exact hY
  have he : (fun j : ℕ => Real.log j * BHB.MT.Hsym w.h (j / Y))
      = fun j : ℕ => BHB.MT.Hsym w.h (j * (1 / Y)) * Real.log j := by
    funext j; rw [mul_one_div, mul_comm]
  rw [he]
  refine ⟨hC₀.summable_mul hu BHB.MT.SM2.abs_log_nat_le, ?_⟩
  have h := hA _ _ hC₀ (1 / Y) hu hu1
  rw [BHB.MT.kapF_Hsym] at h
  have hk0 : w.kap1 ≠ 0 := by linarith
  have e1 : (BHB.MT.mom1 (BHB.MT.Hsym w.h) - w.kap1 * Real.log (1 / Y)) / (1 / Y)
      = w.kap1 * Y * (Real.log Y + BHB.MT.mom1 (BHB.MT.Hsym w.h) / w.kap1) := by
    rw [one_div, Real.log_inv]; field_simp; ring
  have e2 : Real.log (2 / (1 / Y)) = Real.log 2 + Real.log Y := by
    rw [div_div_eq_mul_div, div_one, Real.log_mul two_ne_zero hY0.ne']
  rw [e1, e2] at h
  refine h.trans ?_
  have ht0 : 0 ≤ Real.log 2 + Real.log Y := by
    have := Real.log_nonneg hY; have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); linarith
  have ht1 : Real.log 2 + Real.log Y ≤ 1 + Real.log Y := by linarith [Real.log_two_lt_d9]
  calc A * C₀ * (1 / Y) * (Real.log 2 + Real.log Y) ≤ |A| * C₀ * (Real.log 2 + Real.log Y) :=
        mul_le_mul_of_nonneg_right (SmoothAux.le_absC hC₀.nonneg hu.le hu1) ht0
    _ ≤ |A| * C₀ * (1 + Real.log Y) :=
        mul_le_mul_of_nonneg_left ht1 (mul_nonneg (abs_nonneg A) hC₀.nonneg)

theorem smooth_val (w : Weight) : ∃ C : ℝ, ∀ Y : ℝ, 1 ≤ Y → ∀ q : ℕ, q.Prime →
    Summable (fun j : ℕ => (padicValNat q j : ℝ) * BHB.MT.Hsym w.h (j / Y)) ∧
    |∑' j : ℕ, (padicValNat q j : ℝ) * BHB.MT.Hsym w.h (j / Y) - w.kap1 * Y / ((q : ℝ) - 1)|
      ≤ C * (1 + Real.log Y) := by
  obtain ⟨C₀, hC₀⟩ := BHB.MT.tameBy_Hsym w
  obtain ⟨A, hA⟩ := BHB.MT.smooth_sum
  refine ⟨2 * (|A| * C₀), fun Y hY q hq => ?_⟩
  have hY0 : 0 < Y := by linarith
  have hu : (0 : ℝ) < 1 / Y := by positivity
  have hC := hC₀.nonneg
  have hq2 : 2 ≤ q := hq.two_le
  have hq2' : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hq0 : (0 : ℝ) < q := by linarith
  have : Fact q.Prime := ⟨hq⟩
  set H := BHB.MT.Hsym w.h with hHdef

  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ → ℝ, g = fun a j => if q ^ (a + 1) ∣ j then 1 * H (j * (1 / Y)) else 0 :=
    ⟨_, rfl⟩
  have hg0 : ∀ a j, 0 ≤ g a j := by
    intro a j
    simp only [hg]
    split_ifs
    · rw [one_mul]; exact SmoothAux.Hsym_nonneg w _
    · exact le_rfl

  have hrow : ∀ a : ℕ, Summable (g a) ∧
      ∑' j, g a j = ∑' i : ℕ, H (i * ((q : ℝ) ^ (a + 1) * (1 / Y))) := by
    intro a
    have h := BHB.MT.SM1.tsum_dvd hC₀ hu (e := q ^ (a + 1)) (Nat.one_le_pow _ _ hq.pos) 1
    simp only [hg]
    refine ⟨h.1, ?_⟩
    rw [h.2, one_mul]
    push_cast
    rfl

  have hcol : ∀ j : ℕ, HasSum (fun a => g a j) ((padicValNat q j : ℝ) * H (j / Y)) := by
    intro j
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      have e : (fun a => g a 0) = fun _ => (0 : ℝ) := by
        funext a
        simp only [hg, hHdef, Nat.cast_zero, zero_mul, BHB.MT.Hsym_zero, mul_zero, ite_self]
      rw [e]
      simp
    · have hj0 : j ≠ 0 := hpos.ne'
      have hsupp : ∀ a ∉ Finset.range (padicValNat q j), g a j = 0 := by
        intro a ha
        simp only [Finset.mem_range, not_lt] at ha
        simp only [hg]
        rw [if_neg]
        rw [padicValNat_dvd_iff_le hj0]
        omega
      have hin : ∀ a ∈ Finset.range (padicValNat q j), g a j = H (j / Y) := by
        intro a ha
        simp only [Finset.mem_range] at ha
        simp only [hg]
        rw [if_pos ((padicValNat_dvd_iff_le hj0).2 (by omega)), one_mul, mul_one_div]
      have h : HasSum (fun a => g a j) (∑ a ∈ Finset.range (padicValNat q j), g a j) :=
        hasSum_sum_of_ne_finset_zero hsupp
      rw [Finset.sum_congr rfl hin, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
      exact h

  have hRa : ∀ a : ℕ, |∑' i : ℕ, H (i * ((q : ℝ) ^ (a + 1) * (1 / Y))) - w.kap1 * (Y / (q : ℝ) ^ (a + 1))|
      ≤ |A| * C₀ * min 1 (Y / (q : ℝ) ^ (a + 1)) := by
    intro a
    have hu' : 0 < (q : ℝ) ^ (a + 1) * (1 / Y) := by positivity
    have h := hA _ _ hC₀ _ hu'
    rw [BHB.MT.kapF_Hsym] at h
    have e1 : w.kap1 / ((q : ℝ) ^ (a + 1) * (1 / Y)) = w.kap1 * (Y / (q : ℝ) ^ (a + 1)) := by
      field_simp
    have e2 : 1 / ((q : ℝ) ^ (a + 1) * (1 / Y)) = Y / (q : ℝ) ^ (a + 1) := by field_simp
    rw [e1, e2] at h
    refine h.trans ?_
    have hm0 : 0 ≤ min ((q : ℝ) ^ (a + 1) * (1 / Y)) (Y / (q : ℝ) ^ (a + 1)) :=
      le_min hu'.le (by positivity)
    have hm1 : min ((q : ℝ) ^ (a + 1) * (1 / Y)) (Y / (q : ℝ) ^ (a + 1))
        ≤ min 1 (Y / (q : ℝ) ^ (a + 1)) := by
      refine le_min ?_ (min_le_right _ _)
      rcases le_total ((q : ℝ) ^ (a + 1) * (1 / Y)) 1 with h1 | h1
      · exact (min_le_left _ _).trans h1
      · refine (min_le_right _ _).trans ?_
        rw [div_le_one (by positivity)]
        rw [mul_one_div, one_le_div hY0] at h1
        exact h1
    calc A * C₀ * min ((q : ℝ) ^ (a + 1) * (1 / Y)) (Y / (q : ℝ) ^ (a + 1))
        ≤ |A| * C₀ * min ((q : ℝ) ^ (a + 1) * (1 / Y)) (Y / (q : ℝ) ^ (a + 1)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self A) hC) hm0
      _ ≤ |A| * C₀ * min 1 (Y / (q : ℝ) ^ (a + 1)) :=
          mul_le_mul_of_nonneg_left hm1 (mul_nonneg (abs_nonneg _) hC)

  have hM : HasSum (fun a : ℕ => w.kap1 * (Y / (q : ℝ) ^ (a + 1))) (w.kap1 * Y / ((q : ℝ) - 1)) := by
    have hr0 : (0 : ℝ) ≤ 1 / q := by positivity
    have hr1 : (1 : ℝ) / q < 1 := by rw [div_lt_one hq0]; linarith
    have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (w.kap1 * Y / q)
    have e : (fun a : ℕ => w.kap1 * (Y / (q : ℝ) ^ (a + 1)))
        = fun a : ℕ => w.kap1 * Y / q * (1 / (q : ℝ)) ^ a := by
      funext a
      rw [one_div_pow, pow_succ]
      field_simp
    rw [e]
    have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
    have e2 : (1 : ℝ) - 1 / q = (q - 1) / q := by field_simp
    have e3 : w.kap1 * Y / ((q : ℝ) - 1) = w.kap1 * Y / q * (1 - 1 / (q : ℝ))⁻¹ := by
      rw [e2, inv_div]
      field_simp
    rw [e3]
    exact h

  obtain ⟨hEs, hEb⟩ := SmoothAux.sum_min_geom hY hq2
  have hD : Summable (fun a : ℕ => ∑' i : ℕ, H (i * ((q : ℝ) ^ (a + 1) * (1 / Y)))
      - w.kap1 * (Y / (q : ℝ) ^ (a + 1))) :=
    Summable.of_norm_bounded (hEs.mul_left (|A| * C₀)) (fun a => by
      rw [Real.norm_eq_abs]; exact hRa a)
  have hR : Summable (fun a : ℕ => ∑' i : ℕ, H (i * ((q : ℝ) ^ (a + 1) * (1 / Y)))) :=
    (hD.add hM.summable).congr (fun a => by ring)

  have hU : Summable (Function.uncurry g) := by
    show Summable (fun p : ℕ × ℕ => g p.1 p.2)
    rw [summable_prod_of_nonneg (fun p => hg0 p.1 p.2)]
    exact ⟨fun a => (hrow a).1, hR.congr (fun a => ((hrow a).2).symm)⟩
  have hswap := hU.tsum_comm' (fun a => (hrow a).1) (fun j => (hcol j).summable)
  have hval : ∑' j : ℕ, (padicValNat q j : ℝ) * H (j / Y)
      = ∑' a : ℕ, ∑' i : ℕ, H (i * ((q : ℝ) ^ (a + 1) * (1 / Y))) := by
    calc ∑' j : ℕ, (padicValNat q j : ℝ) * H (j / Y) = ∑' j : ℕ, ∑' a : ℕ, g a j :=
          tsum_congr (fun j => (hcol j).tsum_eq.symm)
      _ = ∑' a : ℕ, ∑' j : ℕ, g a j := hswap
      _ = ∑' a : ℕ, ∑' i : ℕ, H (i * ((q : ℝ) ^ (a + 1) * (1 / Y))) :=
          tsum_congr (fun a => (hrow a).2)
  constructor
  · have hU' : Summable (Function.uncurry g ∘ Prod.swap) := hU.comp_injective Prod.swap_injective
    have hU'' : Summable (fun p : ℕ × ℕ => g p.2 p.1) := hU'
    exact hU''.prod.congr (fun j => (hcol j).tsum_eq)
  · rw [hval, ← hM.tsum_eq, ← hR.tsum_sub hM.summable]
    have hb := tsum_of_norm_bounded (hEs.mul_left (|A| * C₀)).hasSum (fun a => by
      rw [Real.norm_eq_abs]; exact hRa a)
    rw [Real.norm_eq_abs] at hb
    refine hb.trans ?_
    rw [tsum_mul_left]
    calc |A| * C₀ * ∑' a : ℕ, min 1 (Y / (q : ℝ) ^ (a + 1)) ≤ |A| * C₀ * (2 * (1 + Real.log Y)) :=
          mul_le_mul_of_nonneg_left hEb (mul_nonneg (abs_nonneg _) hC)
      _ = 2 * (|A| * C₀) * (1 + Real.log Y) := by ring

theorem smooth_kap2 (hRH : RiemannHypothesis) (w : Weight) : ∃ β₀ β₁ C : ℝ, ∀ Y : ℝ, 1 ≤ Y →
    Summable (fun j : ℕ => BHB.MT.kap2 j * BHB.MT.Hsym w.h (j / Y)) ∧
    |∑' j : ℕ, BHB.MT.kap2 j * BHB.MT.Hsym w.h (j / Y) - w.kap1 * Y * Qpoly β₀ β₁ (Real.log Y)|
      ≤ C * Y ^ (1 - δ) := by
  obtain ⟨b, c, D, hD, hK⟩ := ReflectedPrincipal.kap2_summatory_of_RH hRH
  obtain ⟨C₀, hC₀⟩ := BHB.MT.tameBy_Hsym w
  have hk : 1 ≤ w.kap1 := BHB.Final.one_le_kap1 w.toHeightWeight
  have hk0 : w.kap1 ≠ 0 := by linarith
  refine ⟨(SmoothAux.mom2 (BHB.MT.Hsym w.h) / 2 + (b + 1) * BHB.MT.mom1 (BHB.MT.Hsym w.h)) / w.kap1 + b + c,
    BHB.MT.mom1 (BHB.MT.Hsym w.h) / w.kap1 + b + 1,
    |c| * C₀ + C₀ * (2 + |b + 1| + |b + c|) + D * C₀, fun Y hY => ?_⟩
  obtain ⟨hs, hb⟩ := SmoothAux.kap2_general hC₀ hD hK hY
  refine ⟨hs, ?_⟩
  rw [BHB.MT.kapF_Hsym] at hb
  have e : w.kap1 * Y * Qpoly
      ((SmoothAux.mom2 (BHB.MT.Hsym w.h) / 2 + (b + 1) * BHB.MT.mom1 (BHB.MT.Hsym w.h)) / w.kap1 + b + c)
      (BHB.MT.mom1 (BHB.MT.Hsym w.h) / w.kap1 + b + 1) (Real.log Y)
      = Y * ((Real.log Y ^ 2 / 2 + (b + 1) * Real.log Y + (b + c)) * w.kap1
        + (Real.log Y + b + 1) * BHB.MT.mom1 (BHB.MT.Hsym w.h) + SmoothAux.mom2 (BHB.MT.Hsym w.h) / 2) := by
    unfold Qpoly
    field_simp
    ring
  rw [e]
  exact hb

theorem smooth_sums (hRH : RiemannHypothesis) (w : Weight) : ∃ β : Betas, SmoothSums w β := by
  obtain ⟨β₀, β₁, C₁, h₁⟩ := smooth_kap2 hRH w
  obtain ⟨βL, C₂, h₂⟩ := smooth_log w
  exact ⟨⟨β₀, β₁, βL⟩, ⟨⟨C₁, h₁⟩, smooth_one w, ⟨C₂, h₂⟩, smooth_val w⟩⟩

end LowBand
end
end Src_LowBand_Smooth

section Src_LowBand_PerK

noncomputable section
open Complex Filter BHB BHB.Red
open scoped BigOperators ArithmeticFunction Real

namespace LowBand

namespace PerKAux

theorem acoefV_eq {k p : ℕ} (hk : 0 < k) (hp : 0 < p) (M : ℕ) :
    acoefV k p M = BHB.MT.kap2 M + (Real.log p - Real.log k) * Real.log M := by
  have hk₀ : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hp₀ : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [acoefV, BHB.MT.kap2, ← ArithmeticFunction.vonMangoldt_sum (n := M), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn₀ : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hn).ne'
  rw [Real.log_div (mul_ne_zero hn₀ hp₀) hk₀, Real.log_mul hn₀ hp₀]
  ring

theorem tsum_eq_Iper (w : Weight) {T : ℝ} (hT : 0 < T) {k p : ℕ} (hk : 0 < k) (hp : 0 < p)
    (hsq : Squarefree k) :
    ∑' M : ℕ, (acoefV k p M : ℂ) * wmean w.h T ((M:ℝ) * p / k) (rmean k (M * p)) =
      ((Iper w (kred k p) (k * T / (2 * π * p)) (Real.log p - Real.log k) : ℝ) : ℂ) := by
  rw [Iper, Complex.ofReal_tsum]
  refine tsum_congr fun M => ?_
  have hk0 : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have harg : 2 * π * ((M:ℝ) * p / k) / T = (M:ℝ) / (k * T / (2 * π * p)) := by
    field_simp
  rw [BHB.MT.rmean_mul_right hsq, Nat.gcd_comm, wmean, harg, acoefV_eq hk hp, BHB.MT.Hsym]
  unfold kred
  push_cast
  ring

end PerKAux

theorem MainV_eq_Iper (w : Weight) (D : Data) : ∃ T₀ : ℝ, ∀ T ≥ T₀, MainV w D T = ((∑ p ∈ D.S T, D.v T p *
    ∑ k ∈ Krange D.θ T, D.b T k / k * Iper w (kred k p) (k * T / (2 * π * p)) (Real.log p - Real.log k) : ℝ) : ℂ) := by
  refine ⟨2, fun T hT => ?_⟩
  have hT1 : 1 < T := by linarith
  have hT0 : 0 < T := by linarith
  rw [MainV_eq_perp D w hT1, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpP : p.Prime := ((mem_S_iff D hT1).1 hp).1
  rw [Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 0 < k := by
    simp only [Krange, Finset.mem_Icc] at hk
    exact hk.1
  rw [Complex.ofReal_mul]
  by_cases hsq : Squarefree k
  · rw [PerKAux.tsum_eq_Iper w hT0 hk1 hpP.pos hsq]
  · rw [b_eq_zero_of_not_squarefree D hsq]
    simp

namespace PerKAux

theorem sum_mul_moebius_div {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, (d : ℝ) * (ArithmeticFunction.moebius (n / d) : ℝ) = (Nat.totient n : ℝ) := by
  have h : ∑ x ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℝ) * (x.2 : ℝ) =
      (Nat.totient n : ℝ) :=
    (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ)
      (f := fun n => (Nat.totient n : ℝ)) (g := fun n => (n : ℝ))).1 (fun m _ => by
        show ∑ i ∈ m.divisors, (Nat.totient i : ℝ) = (m : ℝ)
        exact_mod_cast Nat.sum_totient m) n hn
  rw [← h, Nat.sum_divisorsAntidiagonal' (fun a b => (ArithmeticFunction.moebius a : ℝ) * (b : ℝ))]
  exact Finset.sum_congr rfl fun d _ => mul_comm _ _

end PerKAux

theorem rmean_ramanujan {K : ℕ} (hK : Squarefree K) (M : ℕ) :
    rmean K M = (∑ d ∈ K.divisors, if d ∣ M then (d : ℝ) * (ArithmeticFunction.moebius (K / d) : ℝ) else 0)
      / (Nat.totient K : ℝ) := by
  have hK0 : K ≠ 0 := hK.ne_zero
  obtain ⟨g, hg⟩ : ∃ g, g = Nat.gcd K M := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = K / g := ⟨_, rfl⟩
  have hgK : g ∣ K := hg ▸ Nat.gcd_dvd_left K M
  have hKgh : K = g * h := by rw [hh, Nat.mul_div_cancel' hgK]
  have hg0 : 0 < g := hg ▸ Nat.gcd_pos_of_pos_left M (Nat.pos_of_ne_zero hK0)
  have hsq : Squarefree (g * h) := by rw [← hKgh]; exact hK
  have hcop : Nat.Coprime g h := (Nat.squarefree_mul_iff.1 hsq).1
  have hfil : K.divisors.filter (· ∣ M) = g.divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, hg, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, h3⟩, Nat.gcd_ne_zero_left h2⟩
    · rintro ⟨⟨h1, h3⟩, _⟩
      exact ⟨⟨h1, hK0⟩, h3⟩
  rw [← Finset.sum_filter, hfil]
  have hsum : ∑ d ∈ g.divisors, (d : ℝ) * (ArithmeticFunction.moebius (K / d) : ℝ)
      = (ArithmeticFunction.moebius h : ℝ) * (Nat.totient g : ℝ) := by
    rw [← PerKAux.sum_mul_moebius_div hg0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdg : d ∣ g := Nat.dvd_of_mem_divisors hd
    have hKd : K / d = (g / d) * h := by
      rw [hKgh, Nat.mul_comm g h, Nat.mul_div_assoc h hdg, Nat.mul_comm]
    have hcop' : Nat.Coprime (g / d) h := Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hdg) hcop
    rw [hKd, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop']
    push_cast
    ring
  rw [hsum]
  have hφ : (Nat.totient K : ℝ) = (Nat.totient g : ℝ) * (Nat.totient h : ℝ) := by
    rw [hKgh, Nat.totient_mul hcop]
    push_cast
    ring
  have hg' : (Nat.totient g : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 hg0).ne'
  have hKg : K / Nat.gcd K M = h := by rw [← hg, hh]
  rw [rmean, hKg, hφ]
  field_simp

theorem kap2_mul_sqfree {d j : ℕ} (hd : Squarefree d) (hj : 1 ≤ j) :
    BHB.MT.kap2 (d * j) = BHB.MT.kap2 j + ∑ q ∈ d.primeFactors, Real.log q ^ 2 * (1 + padicValNat q j) := by
  have h := BHB.MT.acoef_mul_sqfree (k := 1) (l := d) (m := j) le_rfl hd hj
  have hd0 : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne_zero
  have hj0 : (j:ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hj)
  have hac : BHB.acoef (1 * d) (d * j) = BHB.MT.kap2 (d * j) - Real.log d * Real.log ((d:ℝ) * j) := by
    rw [BHB.acoef, BHB.MT.kap2, one_mul, ← Nat.cast_mul,
      ← ArithmeticFunction.vonMangoldt_sum (n := d * j), Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hn).ne'
    rw [Real.log_div hn0 hd0]
    ring
  rw [hac] at h
  simp only [Nat.cast_one, one_mul] at h
  rw [Real.log_mul hd0 hj0] at h
  have hsum : ∑ q ∈ d.primeFactors, (1 + (padicValNat q j : ℝ)) * Real.log q ^ 2 =
      ∑ q ∈ d.primeFactors, Real.log q ^ 2 * (1 + padicValNat q j) :=
    Finset.sum_congr rfl fun q _ => mul_comm _ _
  rw [hsum] at h
  linarith

namespace PerKAux

theorem sum_log_sq_le {d : ℕ} (hd : d ≠ 0) :
    ∑ q ∈ d.primeFactors, Real.log q ^ 2 ≤ Real.log d ^ 2 := by
  have hnn : ∀ q ∈ d.primeFactors, 0 ≤ Real.log q := fun q hq =>
    Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_lt.le)
  have hsum : ∑ q ∈ d.primeFactors, Real.log q ≤ Real.log d := by
    rw [← Real.log_prod (fun q hq => by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero)]
    apply Real.log_le_log (Finset.prod_pos fun q hq => by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos)
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (Nat.prod_primeFactors_dvd d)
  have hS0 : 0 ≤ ∑ q ∈ d.primeFactors, Real.log q := Finset.sum_nonneg hnn
  calc ∑ q ∈ d.primeFactors, Real.log q ^ 2
      ≤ ∑ q ∈ d.primeFactors, Real.log q * ∑ q ∈ d.primeFactors, Real.log q := by
        refine Finset.sum_le_sum fun q hq => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hnn hq) (hnn q hq)
    _ = (∑ q ∈ d.primeFactors, Real.log q) ^ 2 := by rw [← Finset.sum_mul, sq]
    _ ≤ Real.log d ^ 2 := pow_le_pow_left₀ hS0 hsum 2

theorem dtau_two_eq (K : ℕ) : BHB.Arith.dtau 2 K = (K.divisors.card : ℝ) := by
  rw [show BHB.Arith.dtau 2 K = ∑ d ∈ K.divisors, BHB.Arith.dtau 1 d from rfl,
    Finset.sum_congr rfl fun d hd => BHB.Arith.dtau_one (Nat.pos_of_mem_divisors hd).ne']
  simp

theorem prod3_le {x y z X Y Z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hX : x ≤ X) (hY : y ≤ Y)
    (hZ : z ≤ Z) : x * y * z ≤ X * Y * Z := by
  have hX0 : 0 ≤ X := le_trans hx hX
  have hY0 : 0 ≤ Y := le_trans hy hY
  exact mul_le_mul (mul_le_mul hX hY hy hX0) hZ hz (mul_nonneg hX0 hY0)

theorem poly_bound {a b z C1 Cv CL : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z) (h1 : 0 ≤ C1)
    (hv : 0 ≤ Cv) (hL : 0 ≤ CL) :
    a ^ 2 * (C1 + Cv * (1 + b)) + z * a * C1 + z * (CL * (1 + b)) ≤
      (2 * C1 + Cv + CL) * ((1 + z) * (1 + b) ^ 2 * (1 + a) ^ 2) := by
  have hA1 : (1:ℝ) ≤ (1 + a) ^ 2 := by nlinarith
  have hAa : a ≤ (1 + a) ^ 2 := by nlinarith
  have hAa2 : a ^ 2 ≤ (1 + a) ^ 2 := by nlinarith
  have hB1 : 1 + b ≤ (1 + b) ^ 2 := by nlinarith
  have hB1' : (1:ℝ) ≤ (1 + b) ^ 2 := by nlinarith
  have p1 : 1 * 1 * a ^ 2 ≤ (1 + z) * (1 + b) ^ 2 * (1 + a) ^ 2 :=
    prod3_le (by norm_num) (by norm_num) (sq_nonneg _) (by linarith) hB1' hAa2
  have p2 : 1 * (1 + b) * a ^ 2 ≤ (1 + z) * (1 + b) ^ 2 * (1 + a) ^ 2 :=
    prod3_le (by norm_num) (by linarith) (sq_nonneg _) (by linarith) hB1 hAa2
  have p3 : z * 1 * a ≤ (1 + z) * (1 + b) ^ 2 * (1 + a) ^ 2 :=
    prod3_le hz (by norm_num) ha (by linarith) hB1' hAa
  have p4 : z * (1 + b) * 1 ≤ (1 + z) * (1 + b) ^ 2 * (1 + a) ^ 2 :=
    prod3_le hz (by linarith) (by norm_num) (by linarith) hB1 hA1
  have q1 := mul_le_mul_of_nonneg_left p1 h1
  have q2 := mul_le_mul_of_nonneg_left p2 hv
  have q3 := mul_le_mul_of_nonneg_left p3 h1
  have q4 := mul_le_mul_of_nonneg_left p4 hL
  have e : a ^ 2 * (C1 + Cv * (1 + b)) + z * a * C1 + z * (CL * (1 + b)) =
      C1 * (1 * 1 * a ^ 2) + Cv * (1 * (1 + b) * a ^ 2) + C1 * (z * 1 * a) + CL * (z * (1 + b) * 1) := by
    ring
  rw [e]
  linarith

theorem sum_powerset_neg_one {s : Finset ℕ} (hs : s ≠ ∅) : ∑ t ∈ s.powerset, (-1:ℝ) ^ t.card = 0 := by
  have h := Finset.sum_powerset_neg_one_pow_card (x := s)
  rw [if_neg hs] at h
  exact_mod_cast h

theorem hasSum_d (w : Weight) {d : ℕ} (hd : Squarefree d) (hd0 : 0 < d) {Y : ℝ} (hY : 0 < Y) (c : ℝ)
    (hH0 : BHB.MT.Hsym w.h 0 = 0) {Sk S1 SL : ℝ} {Sv : ℕ → ℝ}
    (hk : HasSum (fun j : ℕ => BHB.MT.kap2 j * BHB.MT.Hsym w.h (j / (Y / d))) Sk)
    (h1 : HasSum (fun j : ℕ => BHB.MT.Hsym w.h (j / (Y / d))) S1)
    (hL : HasSum (fun j : ℕ => Real.log j * BHB.MT.Hsym w.h (j / (Y / d))) SL)
    (hv : ∀ q ∈ d.primeFactors,
      HasSum (fun j : ℕ => (padicValNat q j : ℝ) * BHB.MT.Hsym w.h (j / (Y / d))) (Sv q)) :
    HasSum (fun M : ℕ => if d ∣ M then (BHB.MT.kap2 M + c * Real.log M) * BHB.MT.Hsym w.h (M / Y) else 0)
      (Sk + ∑ q ∈ d.primeFactors, Real.log q ^ 2 * (S1 + Sv q) + c * Real.log d * S1 + c * SL) := by
  have hinj : Function.Injective (fun j : ℕ => d * j) := fun a b hab => Nat.eq_of_mul_eq_mul_left hd0 hab
  refine (hinj.hasSum_iff ?_).1 ?_
  · intro M hM
    exact if_neg (fun ⟨j, hj⟩ => hM ⟨j, hj.symm⟩)
  have hB : HasSum (fun j : ℕ => ∑ q ∈ d.primeFactors, Real.log q ^ 2 *
      (BHB.MT.Hsym w.h (j / (Y / d)) + (padicValNat q j : ℝ) * BHB.MT.Hsym w.h (j / (Y / d))))
      (∑ q ∈ d.primeFactors, Real.log q ^ 2 * (S1 + Sv q)) :=
    hasSum_sum fun q hq => (h1.add (hv q hq)).mul_left _
  have hC := h1.mul_left (c * Real.log d)
  have hD := hL.mul_left c
  convert ((hk.add hB).add hC).add hD using 1
  funext j
  simp only [Function.comp, if_pos (dvd_mul_right d j)]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [hH0]
  · have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
    have hjR : (j:ℝ) ≠ 0 := by exact_mod_cast hj.ne'
    have harg : ((d * j : ℕ) : ℝ) / Y = (j : ℝ) / (Y / d) := by
      push_cast
      field_simp
    have hlog : Real.log ((d * j : ℕ) : ℝ) = Real.log d + Real.log j := by
      push_cast
      exact Real.log_mul hdR hjR
    rw [kap2_mul_sqfree hd hj, harg, hlog]
    have hs : (∑ q ∈ d.primeFactors, Real.log q ^ 2 * (1 + (padicValNat q j : ℝ))) *
        BHB.MT.Hsym w.h (j / (Y / d)) = ∑ q ∈ d.primeFactors, Real.log q ^ 2 *
        (BHB.MT.Hsym w.h (j / (Y / d)) + (padicValNat q j : ℝ) * BHB.MT.Hsym w.h (j / (Y / d))) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ => by ring
    linear_combination hs

theorem err_d {κ β₀ β₁ βL Y c Cκ C1 CL Cv Sk S1 SL : ℝ} {K d : ℕ} {Sv : ℕ → ℝ}
    (hd0 : 0 < d) (hdK : d ≤ K) (hKY : (K:ℝ) ≤ Y)
    (ek : |Sk - κ * (Y / d) * Qpoly β₀ β₁ (Real.log (Y / d))| ≤ Cκ * (Y / d) ^ (1 - δ))
    (e1 : |S1 - κ * (Y / d)| ≤ C1)
    (eL : |SL - κ * (Y / d) * (Real.log (Y / d) + βL)| ≤ CL * (1 + Real.log (Y / d)))
    (ev : ∀ q ∈ d.primeFactors, |Sv q - κ * (Y / d) / ((q:ℝ) - 1)| ≤ Cv * (1 + Real.log (Y / d))) :
    (d:ℝ) * |(Sk + ∑ q ∈ d.primeFactors, Real.log q ^ 2 * (S1 + Sv q) + c * Real.log d * S1 + c * SL)
        - κ * (Y / d) * (Qpoly β₀ β₁ (Real.log Y - Real.log d) + Aadd d + c * (Real.log Y + βL))|
      ≤ |Cκ| * ((K:ℝ) ^ δ * Y ^ (1 - δ)) +
        (2 * |C1| + |Cv| + |CL|) * (K * (1 + |c|) * (1 + Real.log Y) ^ 2 * (1 + Real.log K) ^ 2) := by
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd0
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd0
  have hdK' : (d:ℝ) ≤ K := by exact_mod_cast hdK
  have hY1 : (1:ℝ) ≤ Y := by linarith
  have hY0 : 0 < Y := by linarith
  have hYd1 : 1 ≤ Y / d := by rw [le_div_iff₀ hdpos]; linarith
  have hYdY : Y / d ≤ Y := div_le_self hY0.le hd1
  set Yd := Y / (d:ℝ) with hYd_def
  have hlogYd : Real.log Yd = Real.log Y - Real.log d := Real.log_div hY0.ne' hdpos.ne'
  have hlYd0 : 0 ≤ Real.log Yd := Real.log_nonneg hYd1
  have hlYdY : Real.log Yd ≤ Real.log Y := Real.log_le_log (by linarith) hYdY
  have hlY0 : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hld0 : 0 ≤ Real.log d := Real.log_nonneg hd1
  have hldK : Real.log d ≤ Real.log K := Real.log_le_log hdpos hdK'
  have hlK0 : 0 ≤ Real.log K := le_trans hld0 hldK
  have hsqK : ∑ q ∈ d.primeFactors, Real.log q ^ 2 ≤ Real.log K ^ 2 :=
    le_trans (sum_log_sq_le hd0.ne') (pow_le_pow_left₀ hld0 hldK 2)

  have hAq : κ * Yd * Aadd d =
      ∑ q ∈ d.primeFactors, Real.log q ^ 2 * (κ * Yd + κ * Yd / ((q:ℝ) - 1)) := by
    unfold Aadd
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq1 : (q:ℝ) - 1 ≠ 0 := by
      have h := (Nat.prime_of_mem_primeFactors hq).one_lt
      have : (1:ℝ) < q := by exact_mod_cast h
      linarith
    field_simp
    ring
  have hsplit : ∑ q ∈ d.primeFactors, Real.log q ^ 2 * ((S1 - κ * Yd) + (Sv q - κ * Yd / ((q:ℝ) - 1)))
      = ∑ q ∈ d.primeFactors, Real.log q ^ 2 * (S1 + Sv q) -
        ∑ q ∈ d.primeFactors, Real.log q ^ 2 * (κ * Yd + κ * Yd / ((q:ℝ) - 1)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  have hdec : (Sk + ∑ q ∈ d.primeFactors, Real.log q ^ 2 * (S1 + Sv q) + c * Real.log d * S1 + c * SL)
        - κ * Yd * (Qpoly β₀ β₁ (Real.log Y - Real.log d) + Aadd d + c * (Real.log Y + βL))
      = (Sk - κ * Yd * Qpoly β₀ β₁ (Real.log Yd))
        + ∑ q ∈ d.primeFactors, Real.log q ^ 2 * ((S1 - κ * Yd) + (Sv q - κ * Yd / ((q:ℝ) - 1)))
        + c * Real.log d * (S1 - κ * Yd) + c * (SL - κ * Yd * (Real.log Yd + βL)) := by
    rw [hsplit, hlogYd]
    linear_combination (-1:ℝ) * hAq
  rw [hdec]

  have hT1 : |Sk - κ * Yd * Qpoly β₀ β₁ (Real.log Yd)| ≤ |Cκ| * Yd ^ (1 - δ) :=
    le_trans ek (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (by linarith) _))
  have hC1 : |S1 - κ * Yd| ≤ |C1| := le_trans e1 (le_abs_self _)
  have hlin : ∀ C : ℝ, C * (1 + Real.log Yd) ≤ |C| * (1 + Real.log Y) := fun C =>
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
  have hTL : |SL - κ * Yd * (Real.log Yd + βL)| ≤ |CL| * (1 + Real.log Y) := le_trans eL (hlin CL)
  have hTq : ∀ q ∈ d.primeFactors, |Sv q - κ * Yd / ((q:ℝ) - 1)| ≤ |Cv| * (1 + Real.log Y) :=
    fun q hq => le_trans (ev q hq) (hlin Cv)
  have hT2 : |∑ q ∈ d.primeFactors, Real.log q ^ 2 * ((S1 - κ * Yd) + (Sv q - κ * Yd / ((q:ℝ) - 1)))|
      ≤ Real.log K ^ 2 * (|C1| + |Cv| * (1 + Real.log Y)) := by
    calc _ ≤ ∑ q ∈ d.primeFactors,
          |Real.log q ^ 2 * ((S1 - κ * Yd) + (Sv q - κ * Yd / ((q:ℝ) - 1)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ d.primeFactors, Real.log q ^ 2 * (|C1| + |Cv| * (1 + Real.log Y)) := by
          refine Finset.sum_le_sum fun q hq => ?_
          rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_left (le_trans (abs_add_le _ _) (add_le_add hC1 (hTq q hq)))
            (sq_nonneg _)
      _ = (∑ q ∈ d.primeFactors, Real.log q ^ 2) * (|C1| + |Cv| * (1 + Real.log Y)) := by
          rw [Finset.sum_mul]
      _ ≤ Real.log K ^ 2 * (|C1| + |Cv| * (1 + Real.log Y)) :=
          mul_le_mul_of_nonneg_right hsqK (by positivity)
  have hT3 : |c * Real.log d * (S1 - κ * Yd)| ≤ |c| * Real.log K * |C1| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hld0]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hldK (abs_nonneg _)) hC1 (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) hlK0)
  have hT4 : |c * (SL - κ * Yd * (Real.log Yd + βL))| ≤ |c| * (|CL| * (1 + Real.log Y)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hTL (abs_nonneg _)
  have key : ∀ a b e f : ℝ, |a + b + e + f| ≤ |a| + |b| + |e| + |f| := fun a b e f => by
    have := abs_add_le (a + b + e) f
    have := abs_add_three a b e
    linarith
  set R := Real.log K ^ 2 * (|C1| + |Cv| * (1 + Real.log Y)) + |c| * Real.log K * |C1| +
    |c| * (|CL| * (1 + Real.log Y)) with hR
  have htot := le_trans (key _ _ _ _) (add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4)
  have hR0 : 0 ≤ R := by positivity

  have hpow : (d:ℝ) * Yd ^ (1 - δ) = (d:ℝ) ^ δ * Y ^ (1 - δ) := by
    have h2 : (d:ℝ) ^ δ * (d:ℝ) ^ (1 - δ) = d := by
      rw [← Real.rpow_add hdpos, show δ + (1 - δ) = (1:ℝ) by ring, Real.rpow_one]
    have hne : (d:ℝ) ^ (1 - δ) ≠ 0 := (Real.rpow_pos_of_pos hdpos _).ne'
    rw [hYd_def, Real.div_rpow hY0.le hdpos.le, mul_div_assoc', div_eq_iff hne]
    linear_combination (-(Y ^ (1 - δ))) * h2
  have hdpowK : (d:ℝ) ^ δ ≤ (K:ℝ) ^ δ := Real.rpow_le_rpow hdpos.le hdK' (by norm_num)

  have hRb : R ≤ (2 * |C1| + |Cv| + |CL|) * ((1 + |c|) * (1 + Real.log Y) ^ 2 * (1 + Real.log K) ^ 2) :=
    poly_bound hlK0 hlY0 (abs_nonneg c) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
  calc (d:ℝ) * |(Sk - κ * Yd * Qpoly β₀ β₁ (Real.log Yd))
        + ∑ q ∈ d.primeFactors, Real.log q ^ 2 * ((S1 - κ * Yd) + (Sv q - κ * Yd / ((q:ℝ) - 1)))
        + c * Real.log d * (S1 - κ * Yd) + c * (SL - κ * Yd * (Real.log Yd + βL))|
      ≤ (d:ℝ) * (|Cκ| * Yd ^ (1 - δ) + R) := by
        refine mul_le_mul_of_nonneg_left ?_ hdpos.le
        rw [hR]
        linarith
    _ = |Cκ| * ((d:ℝ) ^ δ * Y ^ (1 - δ)) + d * R := by rw [mul_add, ← hpow]; ring
    _ ≤ |Cκ| * ((K:ℝ) ^ δ * Y ^ (1 - δ)) + K * R := by
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hdK' hR0)
        exact mul_le_mul_of_nonneg_right hdpowK (Real.rpow_nonneg hY0.le _)
    _ ≤ |Cκ| * ((K:ℝ) ^ δ * Y ^ (1 - δ)) +
        K * ((2 * |C1| + |Cv| + |CL|) * ((1 + |c|) * (1 + Real.log Y) ^ 2 * (1 + Real.log K) ^ 2)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hRb (by linarith))
    _ = _ := by ring

end PerKAux

theorem Iper_approx (w : Weight) (β : Betas) (hβ : SmoothSums w β) : ∃ C : ℝ, ∀ K : ℕ, Squarefree K →
    ∀ Y c : ℝ, (K : ℝ) ≤ Y → |Iper w K Y c - w.kap1 * Y / Nat.totient K * Gdiv β K Y c| ≤
      C * (BHB.Arith.dtau 2 K / Nat.totient K) *
        ((K:ℝ) ^ δ * Y ^ (1 - δ) + K * (1 + |c|) * (1 + Real.log Y) ^ 2 * (1 + Real.log K) ^ 2) := by
  obtain ⟨Cκ, hκ⟩ := hβ.kap2
  obtain ⟨C1, h1⟩ := hβ.one
  obtain ⟨CL, hL⟩ := hβ.log
  obtain ⟨Cv, hv⟩ := hβ.val
  obtain ⟨CH, hCH⟩ := BHB.MT.tameBy_Hsym w
  have hH0 : BHB.MT.Hsym w.h 0 = 0 := hCH.zero
  refine ⟨|Cκ| + (2 * |C1| + |Cv| + |CL|), fun K hK Y c hKY => ?_⟩
  have hK0 : K ≠ 0 := hK.ne_zero
  have hK1 : (1:ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hK0
  have hY0 : 0 < Y := by linarith
  have hφ0 : (0:ℝ) < Nat.totient K := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero hK0)
  have hdiv : ∀ d ∈ K.divisors, 0 < d ∧ d ≤ K ∧ Squarefree d ∧ 1 ≤ Y / d := by
    intro d hd
    have hd0 := Nat.pos_of_mem_divisors hd
    have hdK := Nat.divisor_le hd
    refine ⟨hd0, hdK, hK.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd), ?_⟩
    rw [le_div_iff₀ (by exact_mod_cast hd0)]
    have : (d:ℝ) ≤ K := by exact_mod_cast hdK
    linarith

  let V : ℕ → ℝ := fun d =>
    (∑' j : ℕ, BHB.MT.kap2 j * BHB.MT.Hsym w.h (j / (Y / d)))
    + ∑ q ∈ d.primeFactors, Real.log q ^ 2 * ((∑' j : ℕ, BHB.MT.Hsym w.h (j / (Y / d)))
        + ∑' j : ℕ, (padicValNat q j : ℝ) * BHB.MT.Hsym w.h (j / (Y / d)))
    + c * Real.log d * (∑' j : ℕ, BHB.MT.Hsym w.h (j / (Y / d)))
    + c * (∑' j : ℕ, Real.log j * BHB.MT.Hsym w.h (j / (Y / d)))
  let coef : ℕ → ℝ := fun d => (d:ℝ) * (ArithmeticFunction.moebius (K / d) : ℝ) / Nat.totient K
  let Gd : ℕ → ℝ := fun d =>
    Qpoly β.β₀ β.β₁ (Real.log Y - Real.log d) + Aadd d + c * (Real.log Y + β.βL)
  have hsum_d : ∀ d ∈ K.divisors, HasSum (fun M : ℕ =>
      if d ∣ M then (BHB.MT.kap2 M + c * Real.log M) * BHB.MT.Hsym w.h (M / Y) else 0) (V d) := by
    intro d hd
    obtain ⟨hd0, -, hdsq, hYd⟩ := hdiv d hd
    exact PerKAux.hasSum_d w hdsq hd0 hY0 c hH0 (hκ _ hYd).1.hasSum (h1 _ hYd).1.hasSum
      (hL _ hYd).1.hasSum (fun q hq => (hv _ hYd q (Nat.prime_of_mem_primeFactors hq)).1.hasSum)
  have hI : Iper w K Y c = ∑ d ∈ K.divisors, coef d * V d := by
    have hall := hasSum_sum (fun d hd => (hsum_d d hd).mul_left (coef d))
    rw [← hall.tsum_eq, Iper]
    refine tsum_congr fun M => ?_
    rw [rmean_ramanujan hK M, Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp only [coef] <;> ring
  have hG : w.kap1 * Y / Nat.totient K * Gdiv β K Y c =
      ∑ d ∈ K.divisors, coef d * (w.kap1 * (Y / d) * Gd d) := by
    unfold Gdiv
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : (d:ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    simp only [coef, Gd]
    field_simp
  set B := |Cκ| * ((K:ℝ) ^ δ * Y ^ (1 - δ)) +
    (2 * |C1| + |Cv| + |CL|) * (K * (1 + |c|) * (1 + Real.log Y) ^ 2 * (1 + Real.log K) ^ 2) with hB
  have hE : ∀ d ∈ K.divisors, (d:ℝ) * |V d - w.kap1 * (Y / d) * Gd d| ≤ B := by
    intro d hd
    obtain ⟨hd0, hdK, -, hYd⟩ := hdiv d hd
    exact PerKAux.err_d hd0 hdK hKY (hκ _ hYd).2 (h1 _ hYd).2 (hL _ hYd).2
      (fun q hq => (hv _ hYd q (Nat.prime_of_mem_primeFactors hq)).2)
  have hX1 : 0 ≤ (K:ℝ) ^ δ * Y ^ (1 - δ) := by positivity
  have hX2 : 0 ≤ (K:ℝ) * (1 + |c|) * (1 + Real.log Y) ^ 2 * (1 + Real.log K) ^ 2 := by
    have : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
    have : 0 ≤ Real.log K := Real.log_nonneg hK1
    positivity
  have hBle : B ≤ (|Cκ| + (2 * |C1| + |Cv| + |CL|)) *
      ((K:ℝ) ^ δ * Y ^ (1 - δ) + K * (1 + |c|) * (1 + Real.log Y) ^ 2 * (1 + Real.log K) ^ 2) := by
    have h3 : 0 ≤ 2 * |C1| + |Cv| + |CL| := by positivity
    have := mul_nonneg (abs_nonneg Cκ) hX2
    have := mul_nonneg h3 hX1
    rw [hB]
    nlinarith
  rw [hI, hG, ← Finset.sum_sub_distrib, PerKAux.dtau_two_eq]
  calc |∑ d ∈ K.divisors, (coef d * V d - coef d * (w.kap1 * (Y / d) * Gd d))|
      ≤ ∑ d ∈ K.divisors, |coef d * V d - coef d * (w.kap1 * (Y / d) * Gd d)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ K.divisors, B / Nat.totient K := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [← mul_sub, abs_mul]
        have hμ : |(ArithmeticFunction.moebius (K / d) : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        have hcoef : |coef d| ≤ (d:ℝ) / Nat.totient K := by
          simp only [coef]
          rw [abs_div, abs_mul, Nat.abs_cast, abs_of_pos hφ0]
          exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg _) hμ) hφ0.le
        calc |coef d| * |V d - w.kap1 * (Y / d) * Gd d|
            ≤ (d:ℝ) / Nat.totient K * |V d - w.kap1 * (Y / d) * Gd d| :=
              mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
          _ = ((d:ℝ) * |V d - w.kap1 * (Y / d) * Gd d|) / Nat.totient K := by ring
          _ ≤ B / Nat.totient K := div_le_div_of_nonneg_right (hE d hd) hφ0.le
    _ = ((K.divisors.card : ℝ) / Nat.totient K) * B := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ ((K.divisors.card : ℝ) / Nat.totient K) * ((|Cκ| + (2 * |C1| + |Cv| + |CL|)) *
          ((K:ℝ) ^ δ * Y ^ (1 - δ) + K * (1 + |c|) * (1 + Real.log Y) ^ 2 * (1 + Real.log K) ^ 2)) :=
        mul_le_mul_of_nonneg_left hBle (by positivity)
    _ = _ := by ring

namespace PerKAux

def aterm (q : ℕ) : ℝ := Real.log q ^ 2 * ((q : ℝ) / ((q : ℝ) - 1))

theorem sum_divisors_sqfree {K : ℕ} (hK : Squarefree K) (F : ℕ → ℝ) :
    ∑ d ∈ K.divisors, F d = ∑ t ∈ K.primeFactors.powerset, F (∏ p ∈ t, p) := by
  rw [← Nat.divisors_filter_squarefree_of_squarefree hK, Nat.sum_divisors_filter_squarefree hK.ne_zero,
    Nat.factors_eq]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_val]
  rfl

theorem moebius_prod {K : ℕ} {t : Finset ℕ} (ht : t ⊆ K.primeFactors) :
    (ArithmeticFunction.moebius (∏ p ∈ t, p) : ℝ) = (-1) ^ t.card := by
  rw [ArithmeticFunction.isMultiplicative_moebius.map_prod_of_subset_primeFactors K t ht,
    Finset.prod_congr rfl fun p hp =>
      ArithmeticFunction.moebius_apply_prime (Nat.prime_of_mem_primeFactors (ht hp))]
  simp

theorem log_prod_primes {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    Real.log ((∏ p ∈ t, p : ℕ) : ℝ) = ∑ p ∈ t, Real.log p := by
  rw [Nat.cast_prod, Real.log_prod]
  intro p hp
  exact_mod_cast (ht p hp).ne_zero

theorem Aadd_prod {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) : Aadd (∏ p ∈ t, p) = ∑ q ∈ t, aterm q := by
  rw [Aadd, Nat.primeFactors_prod ht]
  rfl

theorem moebius_div {K d : ℕ} (hK : Squarefree K) (hd : d ∣ K) :
    (ArithmeticFunction.moebius (K / d) : ℝ) =
      (ArithmeticFunction.moebius K : ℝ) * (ArithmeticFunction.moebius d : ℝ) := by
  have hKd : K = d * (K / d) := (Nat.mul_div_cancel' hd).symm
  have hsq : Squarefree (d * (K / d)) := by rw [← hKd]; exact hK
  have hcop := (Nat.squarefree_mul_iff.1 hsq).1
  have h1 : ArithmeticFunction.moebius K =
      ArithmeticFunction.moebius d * ArithmeticFunction.moebius (K / d) := by
    conv_lhs => rw [hKd]
    exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
  have h2 := ArithmeticFunction.moebius_sq_eq_one_of_squarefree (hK.squarefree_of_dvd hd)
  have h3 : ArithmeticFunction.moebius (K / d) =
      ArithmeticFunction.moebius K * ArithmeticFunction.moebius d := by
    rw [h1]
    linear_combination (-(ArithmeticFunction.moebius (K / d))) * h2
  exact_mod_cast h3

theorem dd_linear (w : ℕ → ℝ) (s : Finset ℕ) (x : ℝ) :
    HighPrime.divisorDifference w s (fun v => v) x =
      HighPrime.divisorDifference w s (fun v => v ^ 2 / 2 + 1 * v + 0) x -
        HighPrime.divisorDifference w s (fun v => v ^ 2 / 2 + 0 * v + 0) x := by
  unfold HighPrime.divisorDifference
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem Qpoly_fun (β₀ β₁ : ℝ) : Qpoly β₀ β₁ = fun v => v ^ 2 / 2 + β₁ * v + β₀ := rfl

theorem Gdiv_eq_dd (β : Betas) {K : ℕ} (hK : Squarefree K) (Y c : ℝ) :
    Gdiv β K Y c = (ArithmeticFunction.moebius K : ℝ) *
      (HighPrime.divisorDifference (fun j => -Real.log j) K.primeFactors (Qpoly β.β₀ β.β₁) (Real.log Y)
       + HighPrime.divisorDifference aterm K.primeFactors (fun v => v) 0
       + c * (Real.log Y + β.βL) * ∑ t ∈ K.primeFactors.powerset, (-1:ℝ) ^ t.card) := by
  have step1 : Gdiv β K Y c = (ArithmeticFunction.moebius K : ℝ) * ∑ d ∈ K.divisors,
      (ArithmeticFunction.moebius d : ℝ) *
        (Qpoly β.β₀ β.β₁ (Real.log Y - Real.log d) + Aadd d + c * (Real.log Y + β.βL)) := by
    unfold Gdiv
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [moebius_div hK (Nat.dvd_of_mem_divisors hd)]
    ring
  rw [step1, sum_divisors_sqfree hK]
  congr 1
  unfold HighPrime.divisorDifference
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htK : t ⊆ K.primeFactors := Finset.mem_powerset.1 ht
  have hpr : ∀ p ∈ t, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (htK hp)
  rw [moebius_prod htK, log_prod_primes hpr, Aadd_prod hpr]
  simp only [Qpoly, Finset.sum_neg_distrib]
  ring

end PerKAux

theorem Gdiv_one (β : Betas) (Y c : ℝ) : Gdiv β 1 Y c = Qpoly β.β₀ β.β₁ (Real.log Y) + c * (Real.log Y + β.βL) := by
  simp [Gdiv, Aadd]

theorem Gdiv_prime (β : Betas) {q : ℕ} (hq : q.Prime) (Y c : ℝ) : Gdiv β q Y c =
    -Real.log q * Real.log Y + Real.log q ^ 2 / 2 - β.β₁ * Real.log q
      + Real.log q ^ 2 * ((q:ℝ) / ((q:ℝ) - 1)) := by
  have h1q : (1:ℕ) ≠ q := hq.one_lt.ne
  rw [Gdiv, hq.divisors, Finset.sum_pair h1q, Nat.div_one, Nat.div_self hq.pos,
    ArithmeticFunction.moebius_apply_prime hq, ArithmeticFunction.moebius_apply_one]
  simp only [Aadd, Nat.primeFactors_one, hq.primeFactors, Finset.sum_empty, Finset.sum_singleton, Qpoly,
    Nat.cast_one, Real.log_one]
  push_cast
  ring

theorem Gdiv_two (β : Betas) {q₁ q₂ : ℕ} (h₁ : q₁.Prime) (h₂ : q₂.Prime) (hne : q₁ ≠ q₂) (Y c : ℝ) :
    Gdiv β (q₁ * q₂) Y c = Real.log q₁ * Real.log q₂ := by
  have hcop : Nat.Coprime q₁ q₂ := (Nat.coprime_primes h₁ h₂).2 hne
  have hsq : Squarefree (q₁ * q₂) :=
    Nat.squarefree_mul_iff.2 ⟨hcop, h₁.prime.squarefree, h₂.prime.squarefree⟩
  have hs : (q₁ * q₂).primeFactors = {q₁, q₂} := by
    rw [Nat.primeFactors_mul h₁.ne_zero h₂.ne_zero, h₁.primeFactors, h₂.primeFactors,
      Finset.insert_eq]
  have hμ : (ArithmeticFunction.moebius (q₁ * q₂) : ℝ) = 1 := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime h₁, ArithmeticFunction.moebius_apply_prime h₂]
    norm_num
  have hne' : ({q₁, q₂} : Finset ℕ) ≠ ∅ := Finset.ne_empty_of_mem (Finset.mem_insert_self _ _)
  rw [PerKAux.Gdiv_eq_dd β hsq, hs, hμ, PerKAux.sum_powerset_neg_one hne',
    PerKAux.dd_linear, HighPrime.class_two_primes hne, HighPrime.class_two_primes hne,
    PerKAux.Qpoly_fun, HighPrime.class_two_primes hne]
  ring

theorem Gdiv_three (β : Betas) {K : ℕ} (hK : Squarefree K) (h3 : 3 ≤ K.primeFactors.card) (Y c : ℝ) :
    Gdiv β K Y c = 0 := by
  rw [PerKAux.Gdiv_eq_dd β hK]
  obtain ⟨a, ha, b, hb, e, he, hab, hae, hbe⟩ := Finset.two_lt_card.1 (by omega : 2 < K.primeFactors.card)
  set s := K.primeFactors with hs
  have hne : s ≠ ∅ := Finset.ne_empty_of_mem ha
  rw [PerKAux.sum_powerset_neg_one hne]
  have hb' : b ∈ s.erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
  have he' : e ∈ (s.erase a).erase b := Finset.mem_erase.2 ⟨hbe.symm, Finset.mem_erase.2 ⟨hae.symm, he⟩⟩
  set r := ((s.erase a).erase b).erase e with hr
  have e1 : insert e r = (s.erase a).erase b := Finset.insert_erase he'
  have e2 : insert b ((s.erase a).erase b) = s.erase a := Finset.insert_erase hb'
  have e3 : insert a (s.erase a) = s := Finset.insert_erase ha
  have hs' : s = insert a (insert b (insert e r)) := by rw [e1, e2, e3]
  have n1 : a ∉ insert b (insert e r) := by rw [e1, e2]; exact Finset.notMem_erase a s
  have n2 : b ∉ insert e r := by rw [e1]; exact Finset.notMem_erase b _
  have n3 : e ∉ r := Finset.notMem_erase e _
  rw [hs', PerKAux.dd_linear, PerKAux.Qpoly_fun, HighPrime.class_three_primes _ n1 n2 n3,
    HighPrime.class_three_primes _ n1 n2 n3, HighPrime.class_three_primes _ n1 n2 n3]
  ring

end LowBand
end
end Src_LowBand_PerK

section Src_LowBand_SumK

noncomputable section
open Complex Filter BHB BHB.Red
open scoped BigOperators ArithmeticFunction Real

namespace LowBand

namespace SumKAux

theorem eventually_rpow_log_le {a c : ℝ} (hac : a < c) (b : ℕ) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, T ^ a * Real.log T ^ b ≤ T ^ c := by
  obtain ⟨T₀, h⟩ := BHB.Red.eventually_power_le (a := 1 + a - c) (by linarith) b 1 (δ := 1) one_pos
  refine ⟨max T₀ 1, fun T hT => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hT)
  have h1 := h T (le_trans (le_max_left _ _) hT)
  have hTc : 0 < T ^ (c - 1) := Real.rpow_pos_of_pos hT0 _
  have h2 := mul_le_mul_of_nonneg_right h1 hTc.le
  have e1 : T ^ (1 + a - c) * T ^ (c - 1) = T ^ a := by
    rw [← Real.rpow_add hT0]; congr 1; ring
  have e2 : T ^ (1:ℝ) * T ^ (c - 1) = T ^ c := by
    rw [← Real.rpow_add hT0]; congr 1; ring
  rw [Real.rpow_one] at e2
  calc T ^ a * Real.log T ^ b = (1 * T ^ (1 + a - c) * Real.log T ^ b) * T ^ (c - 1) := by
        rw [← e1]; ring
    _ ≤ (1 * T) * T ^ (c - 1) := h2
    _ = T ^ c := by rw [one_mul, e2]

theorem kred_bounds {k p : ℕ} (hk : 1 ≤ k) : 1 ≤ kred k p ∧ kred k p ≤ k := by
  unfold kred
  exact ⟨Nat.div_pos (Nat.gcd_le_left p hk) (Nat.gcd_pos_of_pos_left p hk), Nat.div_le_self _ _⟩

theorem kred_dvd (k p : ℕ) : kred k p ∣ k := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left k p)

theorem eq_of_kred_eq {k p K : ℕ} (hp : p.Prime) (h : kred k p = K) : k = K ∨ k = p * K := by
  unfold kred at h
  have hk : k = k / Nat.gcd k p * Nat.gcd k p := (Nat.div_mul_cancel (Nat.gcd_dvd_left k p)).symm
  rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right k p) with h1 | h1
  · left
    calc k = k / Nat.gcd k p * Nat.gcd k p := hk
      _ = K := by rw [h, h1, mul_one]
  · right
    calc k = k / Nat.gcd k p * Nat.gcd k p := hk
      _ = p * K := by rw [h, h1, mul_comm]

theorem sum_comp_kred_le {p : ℕ} (hp : p.Prime) (N : ℕ) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) :
    ∑ k ∈ Finset.Icc 1 N, g (kred k p) ≤ 2 * ∑ K ∈ Finset.Icc 1 N, g K := by
  have hmaps : ∀ k ∈ Finset.Icc 1 N, kred k p ∈ Finset.Icc 1 N := by
    intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    obtain ⟨h1, h2⟩ := kred_bounds (p := p) hk.1
    exact ⟨h1, h2.trans hk.2⟩
  calc ∑ k ∈ Finset.Icc 1 N, g (kred k p)
      = ∑ K ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N with kred k p = K, g (kred k p) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ K ∈ Finset.Icc 1 N, 2 * g K := by
        refine Finset.sum_le_sum fun K _ => ?_
        calc ∑ k ∈ Finset.Icc 1 N with kred k p = K, g (kred k p)
            = ∑ k ∈ Finset.Icc 1 N with kred k p = K, g K :=
              Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
          _ ≤ ∑ k ∈ ({K, p * K} : Finset ℕ), g K := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hg K
              intro k hk
              rcases eq_of_kred_eq hp (Finset.mem_filter.mp hk).2 with h | h
              · rw [h]; exact Finset.mem_insert_self _ _
              · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          _ = (({K, p * K} : Finset ℕ).card : ℝ) * g K := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * g K := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_two) (hg K)
    _ = 2 * ∑ K ∈ Finset.Icc 1 N, g K := by rw [Finset.mul_sum]

theorem dtau_div_totient_le {K : ℕ} (hK : 1 ≤ K) :
    BHB.Arith.dtau 2 K / (Nat.totient K : ℝ) ≤ BHB.Arith.dtau 2 K ^ 2 / K := by
  have hK0 : (0:ℝ) < K := by exact_mod_cast hK
  have hφ : (0:ℝ) < Nat.totient K := by exact_mod_cast Nat.totient_pos.mpr hK
  have h1 := BHB.Arith.div_totient_le hK
  have hd := BHB.Arith.dtau_nonneg 2 K
  calc BHB.Arith.dtau 2 K / (Nat.totient K : ℝ)
      = (BHB.Arith.dtau 2 K / K) * ((K : ℝ) / Nat.totient K) := by
        field_simp
    _ ≤ (BHB.Arith.dtau 2 K / K) * BHB.Arith.dtau 2 K :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg hd hK0.le)
    _ = BHB.Arith.dtau 2 K ^ 2 / K := by ring

theorem natFloor_le_self {a T : ℝ} (_ha : 0 ≤ a) (ha1 : a ≤ 1) (hT : 1 ≤ T) : (⌊T ^ a⌋₊ : ℝ) ≤ T := by
  have h1 : (⌊T ^ a⌋₊ : ℝ) ≤ T ^ a := Nat.floor_le (Real.rpow_nonneg (by linarith) a)
  have h2 : T ^ a ≤ T ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hT ha1
  rw [Real.rpow_one] at h2
  linarith

theorem log_natFloor_le {a T : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hT : 1 ≤ T) :
    Real.log (⌊T ^ a⌋₊ : ℝ) ≤ Real.log T := by
  rcases Nat.eq_zero_or_pos ⌊T ^ a⌋₊ with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]; exact Real.log_nonneg hT
  · exact Real.log_le_log (by exact_mod_cast h) (natFloor_le_self ha ha1 hT)

theorem add_four_le {A X : ℝ} (hA : 1 ≤ A) (hX : 0 ≤ X) : X + 4 * A ≤ 4 * (A * (X + 1)) := by
  nlinarith

theorem term_le (w : Weight) (D : Data) (β : Betas) {C MP : ℝ}
    (hC : ∀ K : ℕ, Squarefree K → ∀ Y c : ℝ, (K : ℝ) ≤ Y →
      |Iper w K Y c - w.kap1 * Y / Nat.totient K * Gdiv β K Y c| ≤
        C * (BHB.Arith.dtau 2 K / Nat.totient K) *
          ((K:ℝ) ^ δ * Y ^ (1 - δ) + K * (1 + |c|) * (1 + Real.log Y) ^ 2 * (1 + Real.log K) ^ 2))
    (hPb : ∀ x ∈ Set.Icc (0:ℝ) 1, |D.P x| ≤ MP)
    {T : ℝ} (hT1 : 1 < T) {p k : ℕ} (hp1 : (1:ℝ) ≤ p) (h2πp : 2 * π * p ≤ T)
    (hlogp : Real.log p ≤ Real.log T) (hk : k ∈ Krange D.θ T) :
    |D.b T k / k * (Iper w (kred k p) (k * T / (2 * π * p)) (Real.log p - Real.log k)
        - w.kap1 * (k * T / (2 * π * p)) / (Nat.totient (kred k p) : ℝ) *
          Gdiv β (kred k p) (k * T / (2 * π * p)) (Real.log p - Real.log k))|
      ≤ 4 * MP * |C| * ((1 + Real.log T) ^ 5 * ((T / p) ^ (1 - δ) + 1)) *
        (BHB.Arith.dtau 2 (kred k p) / (Nat.totient (kred k p) : ℝ)) := by
  have hθ := D.hθ
  have hθ' := D.hθ'
  have hδ0 : (0:ℝ) < δ := by norm_num
  have hδ1 : δ < 1 := by norm_num
  have hT0 : (0:ℝ) < T := by linarith
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1.le
  have hp0 : (0:ℝ) < p := by linarith
  have hMP0 : 0 ≤ MP := (abs_nonneg _).trans (hPb 0 ⟨le_refl _, zero_le_one⟩)
  have hgnn : 0 ≤ BHB.Arith.dtau 2 (kred k p) / (Nat.totient (kred k p) : ℝ) :=
    div_nonneg (BHB.Arith.dtau_nonneg _ _) (Nat.cast_nonneg _)
  have hTpnn : 0 ≤ (T / p) ^ (1 - δ) := Real.rpow_nonneg (div_nonneg hT0.le hp0.le) _
  have hA1 : 1 ≤ (1 + Real.log T) ^ 5 := one_le_pow₀ (by linarith)
  have hEnn : 0 ≤ (1 + Real.log T) ^ 5 * ((T / p) ^ (1 - δ) + 1) :=
    mul_nonneg (by linarith) (by linarith)
  by_cases hsf : Squarefree k
  swap
  · rw [b_eq_zero_of_not_squarefree D hsf, zero_div, zero_mul, abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMP0) (abs_nonneg C)) hEnn) hgnn
  have hk' := Finset.mem_Icc.mp hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk'.1
  have hk0 : (0:ℝ) < k := by linarith
  have hkT : (k:ℝ) ≤ T :=
    (Nat.cast_le.mpr hk'.2).trans (natFloor_le_self hθ.le (by linarith) hT1.le)
  have hπ3 := Real.pi_gt_three
  have h2π : (1:ℝ) ≤ 2 * π := by linarith
  have h1_2πp : (1:ℝ) ≤ 2 * π * p := one_le_mul_of_one_le_of_one_le h2π hp1
  have hq1 : 1 ≤ T / (2 * π * p) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hb : |D.b T k| ≤ MP := abs_b_le D hPb hT1 hk
  have hKb : 1 ≤ kred k p ∧ kred k p ≤ k := kred_bounds hk'.1
  have hKsf : Squarefree (kred k p) := Squarefree.squarefree_of_dvd (kred_dvd k p) hsf
  set K := kred k p with hKdef
  set Y : ℝ := (k:ℝ) * T / (2 * π * p) with hY
  set c : ℝ := Real.log p - Real.log k with hc
  have hK1 : (1:ℝ) ≤ K := by exact_mod_cast hKb.1
  have hKk : (K:ℝ) ≤ k := by exact_mod_cast hKb.2
  have hYeq : Y = k * (T / (2 * π * p)) := by rw [hY]; ring
  have hkY : (k:ℝ) ≤ Y := by rw [hYeq]; exact le_mul_of_one_le_right hk0.le hq1
  have hYkT : Y ≤ k * T := by rw [hY]; exact div_le_self (by positivity) h1_2πp
  have hKY : (K:ℝ) ≤ Y := hKk.trans hkY
  have hY1 : 1 ≤ Y := hk1.trans hkY
  have hY0 : 0 < Y := by linarith
  have hI := hC K hKsf Y c hKY
  have hlogk : Real.log k ≤ Real.log T := Real.log_le_log hk0 hkT
  have hlogk0 : 0 ≤ Real.log k := Real.log_nonneg hk1
  have hlogK : Real.log K ≤ Real.log T := (Real.log_le_log (by linarith) hKk).trans hlogk
  have hlogK0 : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hlogY0 : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hlogY : Real.log Y ≤ 2 * Real.log T := by
    have := Real.log_le_log hY0 hYkT
    rw [Real.log_mul hk0.ne' hT0.ne'] at this
    linarith
  have hlogp0 : 0 ≤ Real.log p := Real.log_nonneg hp1
  have hc' : |c| ≤ Real.log T := by rw [abs_le]; constructor <;> linarith
  have hbr1 : (K:ℝ) ^ δ * Y ^ (1 - δ) ≤ k * (T / p) ^ (1 - δ) := by
    have hq0 : 0 ≤ T / (2 * π * p) := by linarith
    have e1 : Y ^ (1 - δ) = (k:ℝ) ^ (1 - δ) * (T / (2 * π * p)) ^ (1 - δ) := by
      rw [hYeq, Real.mul_rpow hk0.le hq0]
    have e2 : (k:ℝ) ^ δ * (k:ℝ) ^ (1 - δ) = k := by
      rw [← Real.rpow_add hk0]; norm_num
    have h3 : (K:ℝ) ^ δ ≤ (k:ℝ) ^ δ := Real.rpow_le_rpow (by linarith) hKk hδ0.le
    have h4 : (T / (2 * π * p)) ^ (1 - δ) ≤ (T / p) ^ (1 - δ) := by
      refine Real.rpow_le_rpow hq0 ?_ (by linarith)
      exact div_le_div_of_nonneg_left hT0.le hp0 (le_mul_of_one_le_left hp0.le h2π)
    calc (K:ℝ) ^ δ * Y ^ (1 - δ) ≤ (k:ℝ) ^ δ * Y ^ (1 - δ) :=
          mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hY0.le _)
      _ = k * (T / (2 * π * p)) ^ (1 - δ) := by rw [e1, ← mul_assoc, e2]
      _ ≤ k * (T / p) ^ (1 - δ) := mul_le_mul_of_nonneg_left h4 hk0.le
  have hbr2 : (K:ℝ) * (1 + |c|) * (1 + Real.log Y) ^ 2 * (1 + Real.log K) ^ 2
      ≤ k * (4 * (1 + Real.log T) ^ 5) := by
    have a1 : 1 + |c| ≤ 1 + Real.log T := by linarith
    have a2 : (1 + Real.log Y) ^ 2 ≤ (2 * (1 + Real.log T)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have a3 : (1 + Real.log K) ^ 2 ≤ (1 + Real.log T) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have b1 : (K:ℝ) * (1 + |c|) ≤ k * (1 + Real.log T) :=
      mul_le_mul hKk a1 (by linarith [abs_nonneg c]) hk0.le
    have b2 : (K:ℝ) * (1 + |c|) * (1 + Real.log Y) ^ 2
        ≤ k * (1 + Real.log T) * (2 * (1 + Real.log T)) ^ 2 :=
      mul_le_mul b1 a2 (sq_nonneg _) (mul_nonneg hk0.le (by linarith))
    have b3 : (K:ℝ) * (1 + |c|) * (1 + Real.log Y) ^ 2 * (1 + Real.log K) ^ 2
        ≤ k * (1 + Real.log T) * (2 * (1 + Real.log T)) ^ 2 * (1 + Real.log T) ^ 2 :=
      mul_le_mul b2 a3 (sq_nonneg _) (mul_nonneg (mul_nonneg hk0.le (by linarith)) (sq_nonneg _))
    calc (K:ℝ) * (1 + |c|) * (1 + Real.log Y) ^ 2 * (1 + Real.log K) ^ 2
        ≤ k * (1 + Real.log T) * (2 * (1 + Real.log T)) ^ 2 * (1 + Real.log T) ^ 2 := b3
      _ = k * (4 * (1 + Real.log T) ^ 5) := by ring
  have hbrnn : 0 ≤ (K:ℝ) ^ δ * Y ^ (1 - δ) + K * (1 + |c|) * (1 + Real.log Y) ^ 2 * (1 + Real.log K) ^ 2 :=
    add_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) δ) (Real.rpow_nonneg hY0.le _))
      (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith [abs_nonneg c])) (sq_nonneg _))
        (sq_nonneg _))
  have hbr : (K:ℝ) ^ δ * Y ^ (1 - δ) + K * (1 + |c|) * (1 + Real.log Y) ^ 2 * (1 + Real.log K) ^ 2
      ≤ k * (4 * ((1 + Real.log T) ^ 5 * ((T / p) ^ (1 - δ) + 1))) := by
    calc (K:ℝ) ^ δ * Y ^ (1 - δ) + K * (1 + |c|) * (1 + Real.log Y) ^ 2 * (1 + Real.log K) ^ 2
        ≤ k * (T / p) ^ (1 - δ) + k * (4 * (1 + Real.log T) ^ 5) := add_le_add hbr1 hbr2
      _ = k * ((T / p) ^ (1 - δ) + 4 * (1 + Real.log T) ^ 5) := by ring
      _ ≤ k * (4 * ((1 + Real.log T) ^ 5 * ((T / p) ^ (1 - δ) + 1))) :=
          mul_le_mul_of_nonneg_left (add_four_le hA1 hTpnn) hk0.le
  set g := BHB.Arith.dtau 2 K / (Nat.totient K : ℝ) with hg
  set E := (1 + Real.log T) ^ 5 * ((T / p) ^ (1 - δ) + 1) with hE
  set Br := (K:ℝ) ^ δ * Y ^ (1 - δ) + K * (1 + |c|) * (1 + Real.log Y) ^ 2 * (1 + Real.log K) ^ 2
    with hBr
  have hkne : (k:ℝ) ≠ 0 := hk0.ne'
  calc |D.b T k / k * (Iper w K Y c - w.kap1 * Y / (Nat.totient K : ℝ) * Gdiv β K Y c)|
      = |D.b T k| / k * |Iper w K Y c - w.kap1 * Y / (Nat.totient K : ℝ) * Gdiv β K Y c| := by
        rw [abs_mul, abs_div, Nat.abs_cast]
    _ ≤ MP / k * (|C| * g * (k * (4 * E))) := by
        refine mul_le_mul (div_le_div_of_nonneg_right hb hk0.le) ?_ (abs_nonneg _)
          (div_nonneg hMP0 hk0.le)
        calc |Iper w K Y c - w.kap1 * Y / (Nat.totient K : ℝ) * Gdiv β K Y c| ≤ C * g * Br := hI
          _ ≤ |C| * g * Br :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hgnn) hbrnn
          _ ≤ |C| * g * (k * (4 * E)) :=
              mul_le_mul_of_nonneg_left hbr (mul_nonneg (abs_nonneg C) hgnn)
    _ = 4 * MP * |C| * E * g := by
        rw [div_mul_eq_mul_div, div_eq_iff hkne]
        ring

end SumKAux

theorem sum_kred_le (D : Data) : ∃ C T₀ : ℝ, ∀ T ≥ T₀, ∀ p : ℕ, p.Prime →
    ∑ k ∈ Krange D.θ T, BHB.Arith.dtau 2 (kred k p) / (Nat.totient (kred k p) : ℝ) ≤ C * (1 + Real.log T) ^ 4 := by
  refine ⟨2, 1, fun T hT p hp => ?_⟩
  have hθ := D.hθ
  have hθ' := D.hθ'
  have hKr : Krange D.θ T = Finset.Icc 1 ⌊T ^ D.θ⌋₊ := rfl
  rw [hKr]
  have hg : ∀ n : ℕ, 0 ≤ BHB.Arith.dtau 2 n / (Nat.totient n : ℝ) := fun n =>
    div_nonneg (BHB.Arith.dtau_nonneg 2 n) (Nat.cast_nonneg _)
  have hlog : Real.log (⌊T ^ D.θ⌋₊ : ℝ) ≤ Real.log T :=
    SumKAux.log_natFloor_le hθ.le (by linarith) hT
  have hlogN : 0 ≤ Real.log (⌊T ^ D.θ⌋₊ : ℝ) := Real.log_natCast_nonneg _
  have hS := BHB.Arith.sum_dtau_pow_div_le 2 2 ⌊T ^ D.θ⌋₊
  rw [show (2:ℕ) ^ 2 = 4 by norm_num] at hS
  calc ∑ k ∈ Finset.Icc 1 ⌊T ^ D.θ⌋₊, BHB.Arith.dtau 2 (kred k p) / (Nat.totient (kred k p) : ℝ)
      ≤ 2 * ∑ K ∈ Finset.Icc 1 ⌊T ^ D.θ⌋₊, BHB.Arith.dtau 2 K / (Nat.totient K : ℝ) :=
        SumKAux.sum_comp_kred_le hp _ (fun n => BHB.Arith.dtau 2 n / (Nat.totient n : ℝ)) hg
    _ ≤ 2 * ∑ K ∈ Finset.Icc 1 ⌊T ^ D.θ⌋₊, BHB.Arith.dtau 2 K ^ 2 / K :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun K hK =>
          SumKAux.dtau_div_totient_le (Finset.mem_Icc.mp hK).1) (by norm_num)
    _ ≤ 2 * (1 + Real.log (⌊T ^ D.θ⌋₊ : ℝ)) ^ 4 := mul_le_mul_of_nonneg_left hS (by norm_num)
    _ ≤ 2 * (1 + Real.log T) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 4) (by norm_num)

theorem per_p_le (w : Weight) (D : Data) (β : Betas) (hβ : SmoothSums w β) : ∃ C T₀ : ℝ, ∀ T ≥ T₀, ∀ p ∈ D.S T,
    |∑ k ∈ Krange D.θ T, D.b T k / k * Iper w (kred k p) (k * T / (2 * π * p)) (Real.log p - Real.log k)
      - w.kap1 * (T / (2 * π)) / p * Phi D β T p| ≤ C * (1 + Real.log T) ^ 10 * ((T / p) ^ (1 - δ) + 1) := by
  obtain ⟨MP, hMP1, hMP⟩ := D.exists_MP
  have hPb : ∀ x ∈ Set.Icc (0:ℝ) 1, |D.P x| ≤ MP := fun x hx => (hMP x hx).1
  obtain ⟨C, hC⟩ := Iper_approx w β hβ
  obtain ⟨C₁, T₁, h₁⟩ := sum_kred_le D
  have hs := D.hs
  have hs' := D.hs'
  refine ⟨4 * MP * |C| * |C₁|, max T₁ 64, fun T hT p hp => ?_⟩
  have hT64 : (64:ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT1 : (1:ℝ) < T := by linarith
  have hT0 : (0:ℝ) < T := by linarith
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1.le
  have hp' : p ∈ (Krange D.s₀ T).filter Nat.Prime := hp
  obtain ⟨hpK, hpprime⟩ := Finset.mem_filter.mp hp'
  have hpK' := Finset.mem_Icc.mp hpK
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hpK'.1
  have hp0 : (0:ℝ) < p := by linarith
  have hpT : (p:ℝ) ≤ T ^ D.s₀ :=
    (Nat.cast_le.mpr hpK'.2).trans (Nat.floor_le (Real.rpow_nonneg hT0.le _))
  have hss : T ^ (1/2:ℝ) * T ^ (1/2:ℝ) = T := by
    rw [← Real.rpow_add hT0]; norm_num
  have hsnn : 0 ≤ T ^ (1/2:ℝ) := Real.rpow_nonneg hT0.le _
  have hs8 : (8:ℝ) ≤ T ^ (1/2:ℝ) := by nlinarith
  have hps : (p:ℝ) ≤ T ^ (1/2:ℝ) :=
    hpT.trans (Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith))
  have h2πp : 2 * π * p ≤ T := by
    have hπ := Real.pi_le_four
    calc 2 * π * p ≤ 8 * p := by nlinarith
      _ ≤ 8 * T ^ (1/2:ℝ) := by linarith
      _ ≤ T ^ (1/2:ℝ) * T ^ (1/2:ℝ) := mul_le_mul_of_nonneg_right hs8 hsnn
      _ = T := hss
  have hpT' : (p:ℝ) ≤ T := by nlinarith
  have hlogp : Real.log p ≤ Real.log T := Real.log_le_log hp0 hpT'
  have hdiff : (∑ k ∈ Krange D.θ T, D.b T k / k * Iper w (kred k p) (k * T / (2 * π * p))
        (Real.log p - Real.log k)) - w.kap1 * (T / (2 * π)) / p * Phi D β T p
      = ∑ k ∈ Krange D.θ T, D.b T k / k * (Iper w (kred k p) (k * T / (2 * π * p))
          (Real.log p - Real.log k) - w.kap1 * (k * T / (2 * π * p)) / (Nat.totient (kred k p) : ℝ) *
            Gdiv β (kred k p) (k * T / (2 * π * p)) (Real.log p - Real.log k)) := by
    unfold Phi
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hk0 : (k:ℝ) ≠ 0 := (show (0:ℝ) < k by linarith).ne'
    have hp0' : (p:ℝ) ≠ 0 := hp0.ne'
    rw [mul_sub]
    congr 1
    field_simp
  rw [hdiff]
  have hsumg := h₁ T (le_trans (le_max_left _ _) hT) p hpprime
  have hTpnn : 0 ≤ (T / p) ^ (1 - δ) := Real.rpow_nonneg (div_nonneg hT0.le hp0.le) _
  have hMP0 : 0 ≤ MP := by linarith
  have hE0 : 0 ≤ 4 * MP * |C| * ((1 + Real.log T) ^ 5 * ((T / p) ^ (1 - δ) + 1)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMP0) (abs_nonneg C))
      (mul_nonneg (pow_nonneg (by linarith) 5) (by linarith))
  calc _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Krange D.θ T, 4 * MP * |C| * ((1 + Real.log T) ^ 5 * ((T / p) ^ (1 - δ) + 1)) *
          (BHB.Arith.dtau 2 (kred k p) / (Nat.totient (kred k p) : ℝ)) :=
        Finset.sum_le_sum fun k hk => SumKAux.term_le w D β hC hPb hT1 hp1 h2πp hlogp hk
    _ = 4 * MP * |C| * ((1 + Real.log T) ^ 5 * ((T / p) ^ (1 - δ) + 1)) *
          ∑ k ∈ Krange D.θ T, BHB.Arith.dtau 2 (kred k p) / (Nat.totient (kred k p) : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ 4 * MP * |C| * ((1 + Real.log T) ^ 5 * ((T / p) ^ (1 - δ) + 1)) *
          (|C₁| * (1 + Real.log T) ^ 4) :=
        mul_le_mul_of_nonneg_left (hsumg.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
          (pow_nonneg (by linarith) 4))) hE0
    _ = 4 * MP * |C| * |C₁| * (1 + Real.log T) ^ 9 * ((T / p) ^ (1 - δ) + 1) := by ring
    _ ≤ 4 * MP * |C| * |C₁| * (1 + Real.log T) ^ 10 * ((T / p) ^ (1 - δ) + 1) := by
        have h910 : (1 + Real.log T) ^ 9 ≤ (1 + Real.log T) ^ 10 :=
          pow_le_pow_right₀ (by linarith) (by norm_num)
        have hc0 : 0 ≤ 4 * MP * |C| * |C₁| :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMP0) (abs_nonneg C)) (abs_nonneg _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h910 hc0) (by linarith)

theorem sum_p_le (D : Data) : ∃ C η T₀ : ℝ, 0 < η ∧ ∀ T ≥ T₀,
    ∑ p ∈ D.S T, |D.v T p| * ((1 + Real.log T) ^ 10 * ((T / p) ^ (1 - δ) + 1)) ≤ C * T ^ (1 - η) := by
  obtain ⟨M, hM1, hM⟩ := D.exists_Mf
  have hMf : ∀ x ∈ Set.Icc (0:ℝ) 1, |D.f x| ≤ M := fun x hx => (hM x hx).1
  have hs := D.hs
  have hs' := D.hs'
  have hδ0 : (0:ℝ) < δ := by norm_num
  have hδ1 : δ ≤ 1 := by norm_num
  have hq : 0 < δ * (1 - D.s₀) := mul_pos hδ0 (by linarith)
  have hac : 1 - δ * (1 - D.s₀) < 1 - δ * (1 - D.s₀) / 2 := by linarith
  have hsa : D.s₀ ≤ 1 - δ * (1 - D.s₀) := by
    have : δ * (1 - D.s₀) ≤ 1 * (1 - D.s₀) := mul_le_mul_of_nonneg_right hδ1 (by linarith)
    linarith
  obtain ⟨U, hU⟩ := SumKAux.eventually_rpow_log_le hac 11
  refine ⟨2 * M * 2 ^ 11, δ * (1 - D.s₀) / 2, max U 3, by linarith, fun T hT => ?_⟩
  have hTU : T ≥ U := le_trans (le_max_left _ _) hT
  have hT3 : (3:ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT1 : (1:ℝ) < T := by linarith
  have hT0 : (0:ℝ) < T := by linarith
  have hL1 : 1 ≤ Real.log T := by
    have he : Real.exp 1 ≤ T := by
      have := Real.exp_one_lt_d9
      norm_num at this
      linarith
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hNT : (⌊T ^ D.s₀⌋₊ : ℝ) ≤ T ^ D.s₀ := Nat.floor_le (Real.rpow_nonneg hT0.le _)
  have hlogN : Real.log (⌊T ^ D.s₀⌋₊ : ℝ) ≤ Real.log T :=
    SumKAux.log_natFloor_le hs.le (by linarith) hT1.le
  have hSsub : D.S T ⊆ Finset.Icc 1 ⌊T ^ D.s₀⌋₊ := Finset.filter_subset _ _
  have hXnn : ∀ n : ℕ, 0 ≤ (1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1) := by
    intro n
    have := Real.rpow_nonneg (div_nonneg hT0.le (Nat.cast_nonneg n)) (1 - δ)
    exact mul_nonneg (pow_nonneg (by linarith) 10) (by linarith)
  have step1 : ∑ p ∈ D.S T, |D.v T p| * ((1 + Real.log T) ^ 10 * ((T / p) ^ (1 - δ) + 1))
      ≤ ∑ n ∈ Finset.Icc 1 ⌊T ^ D.s₀⌋₊, M * ((1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1)) := by
    calc ∑ p ∈ D.S T, |D.v T p| * ((1 + Real.log T) ^ 10 * ((T / p) ^ (1 - δ) + 1))
        ≤ ∑ p ∈ D.S T, M * ((1 + Real.log T) ^ 10 * ((T / p) ^ (1 - δ) + 1)) :=
          Finset.sum_le_sum fun p _ =>
            mul_le_mul_of_nonneg_right ((abs_v_le D hMf hT1 p).2) (hXnn p)
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊T ^ D.s₀⌋₊, M * ((1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSsub fun n _ _ =>
            mul_nonneg (by linarith) (hXnn n)
  have hpt : ∀ n ∈ Finset.Icc 1 ⌊T ^ D.s₀⌋₊,
      (T / n) ^ (1 - δ) ≤ T ^ (1 - δ * (1 - D.s₀)) * (1 / (n:ℝ)) := by
    intro n hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hnN : (n:ℝ) ≤ ⌊T ^ D.s₀⌋₊ := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    have hn0 : (0:ℝ) < n := by linarith
    have e1 : (T / n) ^ (1 - δ) = T ^ (1 - δ) * (n:ℝ) ^ δ * (1 / n) := by
      rw [Real.div_rpow hT0.le hn0.le, Real.rpow_sub hn0, Real.rpow_one]
      field_simp
    have h2 : (n:ℝ) ^ δ ≤ T ^ (D.s₀ * δ) := by
      rw [Real.rpow_mul hT0.le]
      exact Real.rpow_le_rpow hn0.le (hnN.trans hNT) hδ0.le
    have e3 : T ^ (1 - δ) * T ^ (D.s₀ * δ) = T ^ (1 - δ * (1 - D.s₀)) := by
      rw [← Real.rpow_add hT0]; congr 1; ring
    rw [e1, ← e3]
    have h4 : 0 ≤ T ^ (1 - δ) := Real.rpow_nonneg hT0.le _
    have h5 : 0 ≤ 1 / (n:ℝ) := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 h4) h5
  have hTa : 0 ≤ T ^ (1 - δ * (1 - D.s₀)) := Real.rpow_nonneg hT0.le _
  have step2 : ∑ n ∈ Finset.Icc 1 ⌊T ^ D.s₀⌋₊, (T / n) ^ (1 - δ)
      ≤ T ^ (1 - δ * (1 - D.s₀)) * (1 + Real.log T) := by
    calc ∑ n ∈ Finset.Icc 1 ⌊T ^ D.s₀⌋₊, (T / n) ^ (1 - δ)
        ≤ ∑ n ∈ Finset.Icc 1 ⌊T ^ D.s₀⌋₊, T ^ (1 - δ * (1 - D.s₀)) * (1 / (n:ℝ)) :=
          Finset.sum_le_sum hpt
      _ = T ^ (1 - δ * (1 - D.s₀)) * ∑ n ∈ Finset.Icc 1 ⌊T ^ D.s₀⌋₊, 1 / (n:ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ T ^ (1 - δ * (1 - D.s₀)) * (1 + Real.log T) :=
          mul_le_mul_of_nonneg_left
            ((BHB.Arith.sum_Icc_one_div_le_one_add_log _).trans (by linarith)) hTa
  have step3 : ∑ n ∈ Finset.Icc 1 ⌊T ^ D.s₀⌋₊, (1:ℝ) ≤ T ^ (1 - δ * (1 - D.s₀)) := by
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    exact hNT.trans (Real.rpow_le_rpow_of_exponent_le hT1.le hsa)
  have hlog11 := hU T hTU
  have hpow : (1 + Real.log T) ^ 11 ≤ 2 ^ 11 * Real.log T ^ 11 := by
    calc (1 + Real.log T) ^ 11 ≤ (2 * Real.log T) ^ 11 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 11
      _ = 2 ^ 11 * Real.log T ^ 11 := by ring
  have hM0 : 0 ≤ M := by linarith
  have hL10 : 0 ≤ (1 + Real.log T) ^ 10 := pow_nonneg (by linarith) 10
  calc ∑ p ∈ D.S T, |D.v T p| * ((1 + Real.log T) ^ 10 * ((T / p) ^ (1 - δ) + 1))
      ≤ ∑ n ∈ Finset.Icc 1 ⌊T ^ D.s₀⌋₊, M * ((1 + Real.log T) ^ 10 * ((T / n) ^ (1 - δ) + 1)) := step1
    _ = M * (1 + Real.log T) ^ 10 * (∑ n ∈ Finset.Icc 1 ⌊T ^ D.s₀⌋₊, (T / n) ^ (1 - δ)
          + ∑ n ∈ Finset.Icc 1 ⌊T ^ D.s₀⌋₊, (1:ℝ)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        ring
    _ ≤ M * (1 + Real.log T) ^ 10 * (T ^ (1 - δ * (1 - D.s₀)) * (1 + Real.log T)
          + T ^ (1 - δ * (1 - D.s₀))) :=
        mul_le_mul_of_nonneg_left (add_le_add step2 step3) (mul_nonneg hM0 hL10)
    _ = 2 * M * ((1 + Real.log T) ^ 10 * (1 + Real.log T) * T ^ (1 - δ * (1 - D.s₀)))
          - M * (1 + Real.log T) ^ 10 * T ^ (1 - δ * (1 - D.s₀)) * Real.log T := by ring
    _ ≤ 2 * M * ((1 + Real.log T) ^ 11 * T ^ (1 - δ * (1 - D.s₀))) := by
        have : 0 ≤ M * (1 + Real.log T) ^ 10 * T ^ (1 - δ * (1 - D.s₀)) * Real.log T :=
          mul_nonneg (mul_nonneg (mul_nonneg hM0 hL10) hTa) (by linarith)
        have e : (1 + Real.log T) ^ 10 * (1 + Real.log T) = (1 + Real.log T) ^ 11 := by ring
        rw [e]
        linarith
    _ ≤ 2 * M * (2 ^ 11 * Real.log T ^ 11 * T ^ (1 - δ * (1 - D.s₀))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hTa) (by linarith)
    _ = 2 * M * 2 ^ 11 * (T ^ (1 - δ * (1 - D.s₀)) * Real.log T ^ 11) := by ring
    _ ≤ 2 * M * 2 ^ 11 * T ^ (1 - δ * (1 - D.s₀) / 2) :=
        mul_le_mul_of_nonneg_left hlog11 (by positivity)

theorem MainV_approx_Phi (w : Weight) (D : Data) (β : Betas) (hβ : SmoothSums w β) : ∃ C η T₀ : ℝ, 0 < η ∧
    ∀ T ≥ T₀, ‖MainV w D T - ((w.kap1 * (T / (2 * π)) * ∑ p ∈ D.S T, D.v T p / p * Phi D β T p : ℝ) : ℂ)‖
      ≤ C * T ^ (1 - η) := by
  obtain ⟨T₁, h₁⟩ := MainV_eq_Iper w D
  obtain ⟨C₂, T₂, h₂⟩ := per_p_le w D β hβ
  obtain ⟨C₃, η, T₃, hη, h₃⟩ := sum_p_le D
  refine ⟨|C₂| * C₃, η, max T₁ (max T₂ (max T₃ 1)), hη, fun T hT => ?_⟩
  have hT₁ : T ≥ T₁ := le_trans (le_max_left _ _) hT
  have hT₂ : T ≥ T₂ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT₃ : T ≥ T₃ :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hT
  have hT1 : (1:ℝ) ≤ T :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hT
  rw [h₁ T hT₁, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hsplit : (∑ p ∈ D.S T, D.v T p * ∑ k ∈ Krange D.θ T, D.b T k / k *
        Iper w (kred k p) (k * T / (2 * π * p)) (Real.log p - Real.log k))
      - w.kap1 * (T / (2 * π)) * ∑ p ∈ D.S T, D.v T p / p * Phi D β T p
      = ∑ p ∈ D.S T, D.v T p * ((∑ k ∈ Krange D.θ T, D.b T k / k *
        Iper w (kred k p) (k * T / (2 * π * p)) (Real.log p - Real.log k))
          - w.kap1 * (T / (2 * π)) / p * Phi D β T p) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [hsplit]
  have hC₂ : ∀ p ∈ D.S T, |D.v T p * ((∑ k ∈ Krange D.θ T, D.b T k / k *
        Iper w (kred k p) (k * T / (2 * π * p)) (Real.log p - Real.log k))
          - w.kap1 * (T / (2 * π)) / p * Phi D β T p)| ≤
      |C₂| * (|D.v T p| * ((1 + Real.log T) ^ 10 * ((T / p) ^ (1 - δ) + 1))) := by
    intro p hp
    rw [abs_mul]
    have hX : 0 ≤ (1 + Real.log T) ^ 10 * ((T / p) ^ (1 - δ) + 1) := by
      have hL : 0 ≤ 1 + Real.log T := by linarith [Real.log_nonneg hT1]
      have hTp : 0 ≤ T / p := div_nonneg (by linarith) (Nat.cast_nonneg p)
      have := Real.rpow_nonneg hTp (1 - δ)
      positivity
    calc |D.v T p| * |(∑ k ∈ Krange D.θ T, D.b T k / k *
          Iper w (kred k p) (k * T / (2 * π * p)) (Real.log p - Real.log k))
            - w.kap1 * (T / (2 * π)) / p * Phi D β T p|
        ≤ |D.v T p| * (C₂ * (1 + Real.log T) ^ 10 * ((T / p) ^ (1 - δ) + 1)) :=
          mul_le_mul_of_nonneg_left (h₂ T hT₂ p hp) (abs_nonneg _)
      _ ≤ |D.v T p| * (|C₂| * ((1 + Real.log T) ^ 10 * ((T / p) ^ (1 - δ) + 1))) := by
          rw [mul_assoc C₂]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) hX) (abs_nonneg _)
      _ = _ := by ring
  calc |∑ p ∈ D.S T, D.v T p * ((∑ k ∈ Krange D.θ T, D.b T k / k *
        Iper w (kred k p) (k * T / (2 * π * p)) (Real.log p - Real.log k))
          - w.kap1 * (T / (2 * π)) / p * Phi D β T p)|
      ≤ ∑ p ∈ D.S T, |D.v T p * ((∑ k ∈ Krange D.θ T, D.b T k / k *
        Iper w (kred k p) (k * T / (2 * π * p)) (Real.log p - Real.log k))
          - w.kap1 * (T / (2 * π)) / p * Phi D β T p)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ D.S T, |C₂| * (|D.v T p| * ((1 + Real.log T) ^ 10 * ((T / p) ^ (1 - δ) + 1))) :=
        Finset.sum_le_sum hC₂
    _ = |C₂| * ∑ p ∈ D.S T, |D.v T p| * ((1 + Real.log T) ^ 10 * ((T / p) ^ (1 - δ) + 1)) := by
        rw [Finset.mul_sum]
    _ ≤ |C₂| * (C₃ * T ^ (1 - η)) := mul_le_mul_of_nonneg_left (h₃ T hT₃) (abs_nonneg _)
    _ = |C₂| * C₃ * T ^ (1 - η) := by ring

end LowBand
end
end Src_LowBand_SumK
