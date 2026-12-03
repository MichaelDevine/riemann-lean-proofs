/- Public analytic layer from Kristian Muri Knausgård's Lean development "A formal proof, assuming the
   Riemann hypothesis, that at least 85.669% of the zeros of the Riemann zeta function are distinct"
   (28 November 2026, Apache-2.0), split by source section into modules for separate compilation.
   NOTICE.md reproduces the original notice and credits and records the one modified line.
   This module holds that modified line: the module test of the transport command in section
   Src_Distinct67_WPC_Transport also accepts the names of the split modules.
   Redistributed by Michael Devine, mike@circumjovial.com, https://circumjovial.com
   SPDX-License-Identifier: Apache-2.0 -/
import PublicLayer040
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section Src_Distinct67_MeanValue

open MeasureTheory Filter
open scoped BigOperators Real

noncomputable section

namespace Distinct67

structure DPoly where
  coef : ℝ → ℕ → ℝ
  len : ℝ

def DPoly.eval (A : DPoly) (T : ℝ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊T ^ A.len⌋₊, (A.coef T n : ℂ) * (n : ℂ) ^ (-s)

structure DPoly.HasKernel (A : DPoly) (K : Kern) (R : ℕ) : Prop where
  deg : ∀ r, R < r → ∀ u, K.f r u = 0
  klen : K.LenLE A.len
  k1 : ∀ T n, A.coef T n ≠ 0 → n.primeFactors.card ≤ R
  k2 : ∃ C : ℝ, ∀ T, 1 < T → ∀ n, |A.coef T n| ≤ C * ∏ p ∈ n.primeFactors, un T p
  k3 : ∀ T, 1 < T → ∀ (r : ℕ) (p : Fin r → ℕ), StrictMono p → (∀ i, (p i).Prime) →
    A.coef T (∏ i, p i) = (∏ i, un T (p i)) * K.f r (fun i => un T (p i))

def sigma1 (a c : ℕ → ℝ) (X : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 X, a n * c n / n

def sigma2 (a c : ℕ → ℝ) (X : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc 2 X, ∑ n ∈ Finset.Icc 1 X,
    ArithmeticFunction.vonMangoldt l / (l * n) * (a (l * n) * c n + a n * c (l * n))

namespace WPB

theorem cpow_neg_eq_conj_phase (hRH : RiemannHypothesis) {T : ℝ} (hT : 1 < T) {n : ℕ} (hn : 1 ≤ n)
    (z : Zeta23.zetaZeroConfig.carrier) :
    (n : ℂ) ^ (-(z : ℂ)) =
      (((Real.sqrt n)⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (TMA.phase T 1 (z : ℂ) (TMA.lamOf T 1 n)) := by
  rw [BHB.Red.natCast_cpow_neg_zero hRH hn z]
  congr 1
  unfold TMA.phase TMA.lamOf
  rw [← Complex.exp_conj]
  congr 1
  have hlog : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  have h : (1 * Real.log T * (z : ℂ).im * (Real.log n / (1 * Real.log T)) : ℝ) =
      (z : ℂ).im * Real.log n := by
    field_simp
  rw [h, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

theorem dirichlet_eq_conj_polynomial (hRH : RiemannHypothesis) {T : ℝ} (hT : 1 < T) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n) (a : ℕ → ℝ) (z : Zeta23.zetaZeroConfig.carrier) :
    ∑ n ∈ S, (a n : ℂ) * (n : ℂ) ^ (-(z : ℂ)) =
      starRingEnd ℂ (FejerPrimeMoments.polynomial S (fun n => a n / Real.sqrt n) T 1 z) := by
  unfold FejerPrimeMoments.polynomial
  rw [map_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [cpow_neg_eq_conj_phase hRH hT (hS n hn) z, map_mul, Complex.conj_ofReal]
  push_cast
  ring

theorem re_conj_mul_star_conj (x y : ℂ) :
    (starRingEnd ℂ x * star (starRingEnd ℂ y)).re = (x * starRingEnd ℂ y).re := by
  simp [Complex.mul_re]

theorem sqrt_coeff_eq {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (A B L : ℝ) :
    A / Real.sqrt ((m * k : ℕ) : ℝ) * (B / Real.sqrt m) * (L / Real.sqrt k) = L / (k * m) * (A * B) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := Real.mul_self_sqrt hm'.le
  have h2 := Real.mul_self_sqrt hk'.le
  rw [Nat.cast_mul, Real.sqrt_mul hm'.le, div_mul_div_comm, div_mul_div_comm]
  have h3 : Real.sqrt m * Real.sqrt k * Real.sqrt m * Real.sqrt k = m * k := by
    calc Real.sqrt m * Real.sqrt k * Real.sqrt m * Real.sqrt k
        = (Real.sqrt m * Real.sqrt m) * (Real.sqrt k * Real.sqrt k) := by ring
      _ = m * k := by rw [h1, h2]
  rw [h3]
  ring

theorem divisorMass_sum (a c : ℕ → ℝ) {X K : ℕ} (hXK : X ≤ K)
    (ha : ∀ n, a n ≠ 0 → 1 ≤ n ∧ n ≤ X) (hc : ∀ n, c n ≠ 0 → 1 ≤ n ∧ n ≤ X) :
    ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc 1 X,
        a n / Real.sqrt n * (c m / Real.sqrt m) * FejerPrimeMoments.divisorMass K n m = sigma2 a c X := by
  have ha0 : ∀ n, X < n → a n = 0 := fun n hn => by
    by_contra h; have := (ha n h).2; omega
  have hc0 : ∀ n, X < n → c n = 0 := fun n hn => by
    by_contra h; have := (hc n h).2; omega
  set S := Finset.Icc 1 X
  have hsub : Finset.Icc 2 X ⊆ Finset.Icc 2 K := Finset.Icc_subset_Icc le_rfl hXK

  have hsplit : ∀ n m, a n / Real.sqrt n * (c m / Real.sqrt m) * FejerPrimeMoments.divisorMass K n m =
      (∑ k ∈ Finset.Icc 2 K, if n = m * k then
        a n / Real.sqrt n * (c m / Real.sqrt m) * TMA.lamCoeff k else 0) +
      ∑ k ∈ Finset.Icc 2 K, if m = n * k then
        a n / Real.sqrt n * (c m / Real.sqrt m) * TMA.lamCoeff k else 0 := by
    intro n m
    unfold FejerPrimeMoments.divisorMass
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  simp only [hsplit, Finset.sum_add_distrib]
  unfold sigma2
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  ·
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun m _ => Finset.sum_comm]
    have hin : ∀ m ∈ S, ∀ k ∈ Finset.Icc 2 K, (∑ n ∈ S, if n = m * k then
        a n / Real.sqrt n * (c m / Real.sqrt m) * TMA.lamCoeff k else 0) =
        a (m * k) / Real.sqrt ((m * k : ℕ) : ℝ) * (c m / Real.sqrt m) * TMA.lamCoeff k := by
      intro m _ k _
      rw [Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · have : X < m * k := by
          by_contra h'
          exact h (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (by
            intro h0; rcases Nat.mul_eq_zero.mp h0 with h0 | h0 <;> simp_all [S]), by omega⟩)
        rw [ha0 _ this]; ring
    rw [Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun k hk => hin m hm k hk]
    rw [Finset.sum_comm]
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
      unfold TMA.lamCoeff
      rw [sqrt_coeff_eq hm1 hk1, mul_comm m k]
    · intro k hk hk'
      have hkX : X < k := by
        simp only [Finset.mem_Icc, not_and, not_le] at hk' hk
        exact hk' hk.1
      refine Finset.sum_eq_zero fun m hm => ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      rw [ha0 (m * k) (by nlinarith)]; ring
  ·
    rw [Finset.sum_congr rfl fun n _ => Finset.sum_comm]
    have hin : ∀ n ∈ S, ∀ k ∈ Finset.Icc 2 K, (∑ m ∈ S, if m = n * k then
        a n / Real.sqrt n * (c m / Real.sqrt m) * TMA.lamCoeff k else 0) =
        c (n * k) / Real.sqrt ((n * k : ℕ) : ℝ) * (a n / Real.sqrt n) * TMA.lamCoeff k := by
      intro n _ k _
      rw [Finset.sum_ite_eq']
      split_ifs with h
      · ring
      · have : X < n * k := by
          by_contra h'
          exact h (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (by
            intro h0; rcases Nat.mul_eq_zero.mp h0 with h0 | h0 <;> simp_all [S]), by omega⟩)
        rw [hc0 _ this]; ring
    rw [Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun k hk => hin n hn k hk]
    rw [Finset.sum_comm]
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
      unfold TMA.lamCoeff
      rw [sqrt_coeff_eq hn1 hk1, mul_comm n k]
      ring
    · intro k hk hk'
      have hkX : X < k := by
        simp only [Finset.mem_Icc, not_and, not_le] at hk' hk
        exact hk' hk.1
      refine Finset.sum_eq_zero fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [hc0 (n * k) (by nlinarith)]; ring

end WPB

theorem mean_value_a (hRH : RiemannHypothesis) (w : TMA.HeightWeight) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ T : ℝ in atTop, ∀ a c : ℕ → ℝ,
      (∀ n, a n ≠ 0 → 1 ≤ n ∧ (n : ℝ) ≤ T ^ s) → (∀ n, c n ≠ 0 → 1 ≤ n ∧ (n : ℝ) ≤ T ^ s) →
      ∃ v : ℝ,
        HasSum (fun z : Zeta23.zetaZeroConfig.carrier => TMA.cw w.h T z *
          ((∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, (a n : ℂ) * (n : ℂ) ^ (-(z : ℂ))) *
            star (∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, (c n : ℂ) * (n : ℂ) ^ (-(z : ℂ)))).re) v ∧
        |v - w.kap1 * (T / (2 * π)) *
            (Real.log (T / (2 * π)) * sigma1 a c ⌊T ^ s⌋₊ - sigma2 a c ⌊T ^ s⌋₊)| ≤
          D * T * (∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, (a n ^ 2 + c n ^ 2) / n) := by
  obtain ⟨D, hD, h⟩ := PairMoments.hermitian_two hRH w hs hs'
  refine ⟨D, hD, ?_⟩
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with T hT hT1 a c ha hc
  set X := ⌊T ^ s⌋₊ with hXdef
  have hS : BHB.Krange s T = Finset.Icc 1 X := rfl
  have hS1 : ∀ n ∈ Finset.Icc 1 X, 1 ≤ n := fun n hn => (Finset.mem_Icc.mp hn).1
  have ha' : ∀ n, a n ≠ 0 → 1 ≤ n ∧ n ≤ X := fun n hn =>
    ⟨(ha n hn).1, Nat.le_floor (ha n hn).2⟩
  have hc' : ∀ n, c n ≠ 0 → 1 ≤ n ∧ n ≤ X := fun n hn =>
    ⟨(hc n hn).1, Nat.le_floor (hc n hn).2⟩
  have hXK : X ≤ TMA.Nmax T 1 := by
    unfold TMA.Nmax
    apply Nat.floor_le_floor
    rw [Real.rpow_one]
    have : T ^ s ≤ T := by
      calc T ^ s ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1.le hs'.le
        _ = T := Real.rpow_one T
    linarith
  obtain ⟨v, hv, hb⟩ := hT (Finset.Icc 1 X) (Finset.Icc 1 X) hS.le hS.le
    (fun n => a n / Real.sqrt n) (fun n => c n / Real.sqrt n)
  refine ⟨v, ?_, ?_⟩
  · have hfun : (fun z : Zeta23.zetaZeroConfig.carrier => TMA.cw w.h T z *
        ((∑ n ∈ Finset.Icc 1 X, (a n : ℂ) * (n : ℂ) ^ (-(z : ℂ))) *
          star (∑ n ∈ Finset.Icc 1 X, (c n : ℂ) * (n : ℂ) ^ (-(z : ℂ)))).re) =
        fun z : Zeta23.zetaZeroConfig.carrier => TMA.cw w.h T z *
          (FejerPrimeMoments.polynomial (Finset.Icc 1 X) (fun n => a n / Real.sqrt n) T 1 (z : ℂ) *
            (starRingEnd ℂ) (FejerPrimeMoments.polynomial (Finset.Icc 1 X)
              (fun n => c n / Real.sqrt n) T 1 (z : ℂ))).re := by
      funext z
      rw [WPB.dirichlet_eq_conj_polynomial hRH hT1 _ hS1 a z,
        WPB.dirichlet_eq_conj_polynomial hRH hT1 _ hS1 c z, WPB.re_conj_mul_star_conj]
    rw [hfun]
    exact hv
  · have hmain : ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc 1 X,
        a n / Real.sqrt n * (c m / Real.sqrt m) * PairMoments.kzero w T n m =
        w.kap1 * (T / (2 * π)) * (Real.log (T / (2 * π)) * sigma1 a c X - sigma2 a c X) := by
      rw [← WPB.divisorMass_sum a c hXK ha' hc']
      unfold PairMoments.kzero sigma1
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
      rw [Finset.sum_congr rfl fun n hn => Finset.sum_ite_eq (Finset.Icc 1 X) n _]
      simp only [Finset.mem_Icc]
      rw [Finset.sum_congr rfl fun n hn => if_pos (Finset.mem_Icc.mp hn)]
      have hsq : ∀ n ∈ Finset.Icc 1 X, a n / Real.sqrt n * (c n / Real.sqrt n) = a n * c n / n := by
        intro n _
        rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg n)]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun n hn => ?_
        rw [← hsq n hn]
        ring
      · refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
    have henergy : ∑ n ∈ Finset.Icc 1 X, (a n / Real.sqrt n) ^ 2 +
        ∑ m ∈ Finset.Icc 1 X, (c m / Real.sqrt m) ^ 2 =
        ∑ n ∈ Finset.Icc 1 X, (a n ^ 2 + c n ^ 2) / n := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [div_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg n), add_div]
    rw [← hmain, ← henergy]
    exact hb

theorem mean_value_b (hRH : RiemannHypothesis) (w : TMA.HeightWeight) (A C : DPoly) (KA KC : Kern) (RA RC : ℕ)
    (hA : A.HasKernel KA RA) (hC : C.HasKernel KC RC) (hKA : KA.Regular) (hKC : KC.Regular)
    (hlA : A.len < 1) (hlC : C.len < 1) :
    MomentLimit w (fun T z => (A.eval T z * star (C.eval T z)).re) (pairing KA KC) := by
  set s : ℝ := max (max A.len C.len) (1 / 2) with hs
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hs1 : s < 1 := max_lt (max_lt hlA hlC) (by norm_num)
  have hAs : A.len ≤ s := (le_max_left _ _).trans (le_max_left _ _)
  have hCs : C.len ≤ s := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨CA, hCA⟩ := hA.k2
  obtain ⟨CC, hCC⟩ := hC.k2
  have hHA : ∀ᶠ T in atTop,
      WPB.MB.CoefHyp KA s (RA + RC + 1) CA T (WPB.MB.cut (A.coef T) T A.len) := by
    filter_upwards [eventually_gt_atTop 1] with T hT
    exact WPB.MB.coefHyp_of hKA hAs hA.klen (by omega) hT (A.coef T) (hA.k1 T) (hCA T hT) (hA.k3 T hT)
  have hHC : ∀ᶠ T in atTop,
      WPB.MB.CoefHyp KC s (RA + RC + 1) CC T (WPB.MB.cut (C.coef T) T C.len) := by
    filter_upwards [eventually_gt_atTop 1] with T hT
    exact WPB.MB.coefHyp_of hKC hCs hC.klen (by omega) hT (C.coef T) (hC.k1 T) (hCC T hT) (hC.k3 T hT)
  refine WPB.MB.momentLimit_congr_ev (WPB.MB.momentLimit_of_coef w hKA hKC hs1.le
    (WPB.MB.lenLE_mono hA.klen hAs) (WPB.MB.lenLE_mono hC.klen hCs) (R := RA) (by omega) hA.deg
    (fun T => WPB.MB.cut (A.coef T) T A.len) (fun T => WPB.MB.cut (C.coef T) T C.len) CA CC hHA hHC
    (mean_value_a hRH w hs0 hs1)) ?_
  filter_upwards [eventually_ge_atTop 1] with T hT z
  rw [WPB.MB.eval_cut (A.coef T) hT hAs, WPB.MB.eval_cut (C.coef T) hT hCs]
  rfl

namespace WPB

open scoped Pointwise

theorem setIntegral_Ici_comp_smul {n : ℕ} (g : (Fin n → ℝ) → ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ x in Set.Ici (0 : Fin n → ℝ), g (c • x) = (c ^ n)⁻¹ * ∫ x in Set.Ici (0 : Fin n → ℝ), g x := by
  have hset : c • Set.Ici (0 : Fin n → ℝ) = Set.Ici 0 := by
    ext y
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne']
    simp only [Set.mem_Ici, Pi.le_def, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · intro h i
      exact (mul_nonneg_iff_of_pos_left (inv_pos.mpr hc)).mp (h i)
    · intro h i
      exact mul_nonneg (inv_nonneg.mpr hc.le) (h i)
  rw [Measure.setIntegral_comp_smul_of_pos volume g _ hc, Module.finrank_fin_fun, smul_eq_mul, hset]

theorem pairT1_dilate (A C : Kern) (ψ : ℝ) (r : ℕ) (u : Fin r → ℝ) :
    pairT1 (A.dilate ψ) (C.dilate ψ) r u = ψ⁻¹ ^ r * pairT1 A C r (ψ⁻¹ • u) := by
  have hu : (fun i => u i / ψ) = ψ⁻¹ • u := by funext i; simp [div_eq_inv_mul]
  have hp : ∏ i, (ψ⁻¹ • u) i = ψ⁻¹ ^ r * ∏ i, u i := by
    simp [Finset.prod_mul_distrib, Finset.prod_const]
  simp only [pairT1, Kern.dilate, hu, hp]
  ring

theorem pairT2_dilate (A C : Kern) (ψ : ℝ) (r : ℕ) (w : Fin (r + 1) → ℝ) :
    pairT2 (A.dilate ψ) (C.dilate ψ) r w = ψ⁻¹ ^ r * pairT2 A C r (ψ⁻¹ • w) := by
  have hw : (fun i => w i / ψ) = ψ⁻¹ • w := by funext i; simp [div_eq_inv_mul]
  have hiw : (fun i => Fin.init w i / ψ) = Fin.init (ψ⁻¹ • w) := by
    funext i; simp [Fin.init, div_eq_inv_mul]
  have hp : ∏ i, (ψ⁻¹ • w) i = ψ⁻¹ ^ (r + 1) * ∏ i, w i := by
    simp [Finset.prod_mul_distrib, Finset.prod_const]
  simp only [pairT2, Kern.dilate, hw, hiw, hp]
  ring

theorem integral_pairT1_dilate (A C : Kern) {ψ : ℝ} (hψ : 0 < ψ) (r : ℕ) :
    ∫ u in Set.Ici (0 : Fin r → ℝ), pairT1 (A.dilate ψ) (C.dilate ψ) r u =
      ∫ u in Set.Ici (0 : Fin r → ℝ), pairT1 A C r u := by
  simp only [pairT1_dilate]
  rw [integral_const_mul, setIntegral_Ici_comp_smul (pairT1 A C r) (inv_pos.mpr hψ), ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ (inv_ne_zero hψ.ne')), one_mul]

theorem integral_pairT2_dilate (A C : Kern) {ψ : ℝ} (hψ : 0 < ψ) (r : ℕ) :
    ∫ w in Set.Ici (0 : Fin (r + 1) → ℝ), pairT2 (A.dilate ψ) (C.dilate ψ) r w =
      ψ * ∫ w in Set.Ici (0 : Fin (r + 1) → ℝ), pairT2 A C r w := by
  simp only [pairT2_dilate]
  rw [integral_const_mul, setIntegral_Ici_comp_smul (pairT2 A C r) (inv_pos.mpr hψ), ← mul_assoc]
  congr 1
  rw [inv_pow ψ (r + 1), inv_inv, pow_succ, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hψ.ne', one_pow, one_mul]

end WPB

theorem pairing_dilate_affine (A C : Kern) (hA : A.Regular) (hC : C.Regular) :
    ∃ a b : ℝ, ∀ ψ : ℝ, 0 < ψ → pairing (A.dilate ψ) (C.dilate ψ) = a + b * ψ := by
  obtain ⟨R, hR⟩ := hA.deg
  set x : ℕ → ℝ := fun r => (r.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin r → ℝ), pairT1 A C r u with hxdef
  set y : ℕ → ℝ := fun r =>
    -((r.factorial : ℝ)⁻¹ * ∫ w in Set.Ici (0 : Fin (r + 1) → ℝ), pairT2 A C r w) with hydef
  have hx : Summable x := by
    refine summable_of_ne_finset_zero (s := Finset.range (R + 1)) fun r hr => ?_
    have hr' : R < r := by simp at hr; omega
    have h0 : (fun u => pairT1 A C r u) = fun _ => 0 := funext fun u => by simp [pairT1, hR r hr' u]
    simp only [hxdef, h0, integral_zero, mul_zero]
  have hy : Summable y := by
    refine summable_of_ne_finset_zero (s := Finset.range (R + 1)) fun r hr => ?_
    have hr' : R < r := by simp at hr; omega
    have h0 : (fun w => pairT2 A C r w) = fun _ => 0 := funext fun w => by
      simp [pairT2, hR r hr', hR (r + 1) (by omega) w]
    simp only [hydef, h0, integral_zero, mul_zero, neg_zero]
  refine ⟨∑' r, x r, ∑' r, y r, fun ψ hψ => ?_⟩
  have hterm : ∀ r, pairTerm (A.dilate ψ) (C.dilate ψ) r = x r + y r * ψ := by
    intro r
    simp only [pairTerm, WPB.integral_pairT1_dilate A C hψ, WPB.integral_pairT2_dilate A C hψ, hxdef, hydef]
    ring
  unfold pairing
  rw [tsum_congr hterm, hx.tsum_add (hy.mul_right ψ), tsum_mul_right]

namespace WPB

def wordPoly (ψ : ℝ) (W : Word) : DPoly := ⟨fun T n => wordAF ψ T W n, ψ * W.len⟩

theorem wordPoly_eval (ψ T : ℝ) (hT : 1 < T) (W : Word) (s : ℂ) : (wordPoly ψ W).eval T s = W.eval ψ T s :=
  (word_eval_eq ψ T hT W s).symm

theorem wordPoly_hasKernel {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) (W : Word) (hW : W.Regular) (hl : W.len ≤ 1) :
    (wordPoly ψ W).HasKernel (W.kern.dilate ψ) (wordDeg W) where
  deg := word_kern_deg ψ W
  klen := word_kern_lenLE ψ hψ W hW
  k1 := fun T n hn => wordAF_primeFactors ψ T W n hn
  k2 := wordAF_bound ψ hψ hψ1 W hW hl
  k3 := fun T hT r p hp hpr => wordAF_k3 ψ hψ W hW T hT r p hp hpr

end WPB

theorem word_mean (hRH : RiemannHypothesis) (w : TMA.HeightWeight) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1)
    (A C : Word) (hA : A.Regular) (hC : C.Regular) (hlA : A.len ≤ 1) (hlC : C.len ≤ 1) :
    MomentLimit w (fun T z => (A.eval ψ T z * star (C.eval ψ T z)).re)
      (pairing (A.kern.dilate ψ) (C.kern.dilate ψ)) := by
  have hlen : ∀ W : Word, W.len ≤ 1 → ψ * W.len < 1 := fun W hW =>
    (mul_le_mul_of_nonneg_left hW hψ.le).trans_lt (by linarith)
  have h := mean_value_b hRH w (WPB.wordPoly ψ A) (WPB.wordPoly ψ C) (A.kern.dilate ψ) (C.kern.dilate ψ)
    (WPB.wordDeg A) (WPB.wordDeg C) (WPB.wordPoly_hasKernel hψ hψ1.le A hA hlA)
    (WPB.wordPoly_hasKernel hψ hψ1.le C hC hlC) (WPB.word_kern_dilate_regular ψ hψ A hA)
    (WPB.word_kern_dilate_regular ψ hψ C hC) (hlen A hlA) (hlen C hlC)
  intro ε hε
  filter_upwards [h ε hε, eventually_gt_atTop (1 : ℝ)] with T ⟨v, hv, hb⟩ hT
  refine ⟨v, ?_, hb⟩
  simpa only [WPB.wordPoly_eval ψ T hT] using hv

end Distinct67
end
end Src_Distinct67_MeanValue

section Src_Distinct67_WPC_Transport

open Lean Elab Command Meta Term

namespace Distinct67.WPC.Transport

def pre : Name := `Distinct67.WPC

def tapType : Expr := .const `Distinct67.WPC.Tap []

def bases : List Name :=
  [`BHB.Ppoly, `BHB.MT.dPpoly, `BHB.MT.PPpoly, `BHB.MTP.LR2.SPpoly, `BHB.cM, `BHB.cP, `BHB.c2, `BHB.c1,
   `BHB.MTP.leadPoly, `BHB.MTP.Xi, `BHB.M2.kap, `BHB.MTP.AQ.GA2, `Distinct67.WPCSrc.ddPpoly]

def inBHB (env : Environment) (n : Name) : Bool :=
  !(`Distinct67.WPC).isPrefixOf n &&
  match env.getModuleIdxFor? n with
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    m.getRoot == `BHB || (`Distinct67.WPC).isPrefixOf m || m == `Solution.Candidate || m.toString.startsWith "PublicLayer"
  | none => true

def cone (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let bs : NameSet := bases.foldl NameSet.insert {}
  let mut memo : Std.HashMap Name Bool := {}
  let mut visiting : NameSet := {}
  let mut stack : Array (Name × Bool) := roots.map (·, false)
  while !stack.isEmpty do
    let (n, done) := stack.back!
    stack := stack.pop
    if memo.contains n then continue
    if bs.contains n then
      memo := memo.insert n true
      continue
    if !inBHB env n then
      memo := memo.insert n false
      continue
    match env.find? n with
    | none => memo := memo.insert n false
    | some ci =>
      let deps := ci.getUsedConstantsAsSet
      if done then
        memo := memo.insert n (deps.toList.any fun k => memo.getD k false)
      else if !visiting.contains n then

        visiting := visiting.insert n
        stack := stack.push (n, true)
        for k in deps do
          if !memo.contains k && !visiting.contains k then stack := stack.push (k, false)
  return memo.fold (fun acc k v => if v then acc.insert k else acc) {}

def subst (env : Environment) (g : Expr) (e : Expr) : Expr :=
  e.replace fun
    | .const k ls => if env.contains (pre ++ k) then some (mkApp (.const (pre ++ k) ls) g) else none
    | _ => none

def gfv : Expr := .fvar ⟨`_distinct67_wpc_tap⟩

def abstractPi (env : Environment) (e : Expr) : Expr :=
  .forallE `g tapType ((subst env gfv e).abstract #[gfv]) .default

def abstractLam (env : Environment) (e : Expr) : Expr :=
  .lam `g tapType ((subst env gfv e).abstract #[gfv]) .default

structure St where
  done : NameSet := {}
  failed : Std.HashMap Name String := {}
  primary : Array Name := #[]

partial def transport (cn : NameSet) (n : Name) (explore := false) : StateRefT St CoreM Bool := do
  if (← getEnv).contains (pre ++ n) then return true
  if !cn.contains n then return true
  if (← get).failed.contains n then return false
  if bases.contains n then
    modify fun s => { s with failed := s.failed.insert n "base constant without a supplied version",
                             primary := s.primary.push n }
    return false
  let ci ← getConstInfo n
  unless ci matches .thmInfo _ | .defnInfo _ do
    modify fun s => { s with failed := s.failed.insert n "not a definition or theorem",
                             primary := s.primary.push n }
    return false
  for k in ci.getUsedConstantsAsSet do
    if k != n then
      unless ← transport cn k explore do
        modify fun s => { s with failed := s.failed.insert n s!"depends on {k}" }
        return false
  let env ← getEnv
  let name := pre ++ n
  let decl : Declaration ← match ci with
    | .thmInfo t =>
      let tv : TheoremVal := { t with name := name, type := abstractPi env t.type,
                                      value := abstractLam env t.value, all := [name] }
      pure (Declaration.thmDecl tv)
    | .defnInfo d =>
      if d.safety != .safe then throwError "expected a safe definition at {n}"
      let dv : DefinitionVal := { d with name := name, type := abstractPi env d.type,
                                         value := abstractLam env d.value, all := [name] }
      pure (Declaration.defnDecl dv)
    | _ => throwError "unreachable"
  try
    addDecl decl
    if decl matches .defnDecl _ then modifyEnv (addNoncomputable · name)
    modify fun s => { s with done := s.done.insert n }
    return true
  catch ex =>

    unless explore do setEnv env
    let msg ← ex.toMessageData.toString
    modify fun s => { s with failed := s.failed.insert n (msg.take 400).toString,
                             primary := s.primary.push n }
    return explore

elab "#gt_transport " ns:ident+ : command => do
  let roots := ns.map (·.getId)
  let env ← getEnv
  let cn := cone env roots
  let (_, st) ← liftCoreM <| (roots.forM fun n => discard <| transport cn n).run {}
  if st.primary.isEmpty then
    logInfo m!"transported {st.done.size} declarations (cone {cn.size})"
  else
    let lines := st.primary.toList.map fun n => m!"\n• {n}: {st.failed.getD n ""}"
    logError (m!"{st.primary.size} declarations failed ({st.done.size} transported):" ++
      MessageData.joinSep lines "")

elab "#gt_explore " ns:ident+ : command => do
  let roots := ns.map (·.getId)
  let env ← getEnv
  let cn := cone env roots
  let (_, st) ← liftCoreM <| (roots.forM fun n => discard <| transport cn n true).run {}
  let lines := st.primary.toList.map fun n => m!"\n• {n}: {(st.failed.getD n "").take 150}"
  logError (m!"EXPLORE: {st.primary.size} declarations failed ({st.done.size} transported, cone {cn.size}):" ++
    MessageData.joinSep lines "")

def transportedType (n : Name) : CommandElabM (Expr × List Name) := do
  let env ← getEnv
  let ci ← getConstInfo n
  let cn := cone env #[n]
  let (_, st) ← liftCoreM <| (ci.type.getUsedConstantsAsSet.toList.forM fun k =>
    discard <| transport cn k).run {}
  unless st.primary.isEmpty do
    throwError m!"the statement of {n} needs declarations that failed: {st.primary.toList}"
  return (abstractPi (← getEnv) ci.type, ci.levelParams)

elab "#gt_stmt " id:ident : command => do
  let (ty, _) ← transportedType id.getId
  logInfo m!"{ty}"

elab "gt_theorem " id:ident " := " t:term : command => do
  let n := id.getId
  let (ty, lps) ← transportedType n
  liftTermElabM do
    let v ← Term.elabTermEnsuringType t ty
    Term.synthesizeSyntheticMVarsNoPostponing
    let v ← instantiateMVars v
    if v.hasMVar then throwError "unassigned metavariables in the proof of {n}"
    let tv : TheoremVal := { name := pre ++ n, levelParams := lps, type := ty, value := v }
    addDecl (.thmDecl tv)

elab "gt_def " id:ident " := " t:term : command => do
  let n := id.getId
  let (ty, lps) ← transportedType n
  liftTermElabM do
    let v ← Term.elabTermEnsuringType t ty
    Term.synthesizeSyntheticMVarsNoPostponing
    let v ← instantiateMVars v
    if v.hasMVar then throwError "unassigned metavariables in the definition of {n}"
    let dv : DefinitionVal := { name := pre ++ n, levelParams := lps, type := ty, value := v,
                                hints := .abbrev, safety := .safe }
    addDecl (.defnDecl dv)
    modifyEnv (addNoncomputable · (pre ++ n))

end Distinct67.WPC.Transport
end Src_Distinct67_WPC_Transport

section Src_Distinct67_WPC_SrcBasic

open MeasureTheory Complex
open scoped BigOperators Real

noncomputable section

namespace Distinct67.WPCSrc

open BHB BHB.MT

def ddPpoly (_x : ℝ) : ℝ := -1

theorem contDiff_dPpoly : ContDiff ℝ 1 dPpoly := by
  unfold dPpoly
  fun_prop

theorem hasDerivAt_dPpoly' (x : ℝ) : HasDerivAt dPpoly (ddPpoly x) x := hasDerivAt_dPpoly x

theorem continuous_ddPpoly : Continuous ddPpoly := continuous_const

theorem abs_ddPpoly_le {x : ℝ} (_h0 : 0 ≤ x) (_h1 : x ≤ 1) : |ddPpoly x| ≤ 1 := by
  simp [ddPpoly]

theorem continuous_Ppoly : Continuous Ppoly := contDiff_Ppoly.continuous

theorem continuous_dPpoly : Continuous dPpoly := contDiff_dPpoly.continuous

theorem deriv_dPpoly' : deriv dPpoly = ddPpoly := funext fun x => (hasDerivAt_dPpoly' x).deriv

def P1c : ℝ := Ppoly 1
def Ic : ℝ := ∫ x in (0 : ℝ)..1, Ppoly x
def I2c : ℝ := ∫ x in (0 : ℝ)..1, Ppoly x ^ 2
def Jc : ℝ := ∫ x in (0 : ℝ)..1, dPpoly x ^ 2

def cM' (θ : ℝ) : ℝ := P1c ^ 2 / 2 + θ * I2c + Jc / (3 * θ)

def cP' (θ : ℝ) : ℝ := -(P1c ^ 2 / 6 - θ * P1c * Ic - θ ^ 2 * Ic ^ 2 + θ * I2c + Jc / (4 * θ))

def c2' (θ : ℝ) : ℝ := P1c ^ 2 / 3 + θ * P1c * Ic + θ ^ 2 * Ic ^ 2 + Jc / (12 * θ)

def leadPoly' (L₀ ly : ℝ) : ℝ :=
  Jc * L₀ ^ 4 / (8 * ly) + P1c ^ 2 * L₀ ^ 3 / 12 - ly * L₀ ^ 2 * (P1c * Ic - I2c) / 2
    - ly ^ 2 * L₀ * Ic ^ 2 / 2

def Xi' (ly : ℝ) (ε : ℂ) : ℂ :=
  ((3 * Jc : ℝ) : ℂ) / (ly * ε ^ 5) + ((P1c ^ 2 : ℝ) : ℂ) / (2 * ε ^ 4)
    - ((P1c * Ic - I2c : ℝ) : ℂ) * ly / ε ^ 3 - ((Ic ^ 2 / 2 : ℝ) : ℂ) * ly ^ 2 / ε ^ 2

def kap' (i j : ℕ) : ℝ :=
  if i = 0 ∧ j = 0 then Jc
  else if (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) then -(P1c ^ 2 / 2)
  else if i = 1 ∧ j = 1 then I2c
  else 0

def GA2' (ly : ℝ) (lam : ℂ) (V v : ℝ) : ℂ :=
  exp (-lam * (v : ℂ)) * (lam ^ 2 * ((Ppoly ((V - v) / ly) : ℝ) : ℂ)
    + 2 * lam * ((dPpoly ((V - v) / ly) / ly : ℝ) : ℂ) + ((ddPpoly ((V - v) / ly) / ly ^ 2 : ℝ) : ℂ))

theorem P1c_val : P1c = 1 := Ppoly_one

theorem Ic_val : Ic = 7 / 12 := by
  unfold Ic
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_PPpoly x)
    (continuous_Ppoly.intervalIntegrable 0 1), PPpoly_one, PPpoly_zero]
  norm_num

theorem I2c_val : I2c = 17 / 40 := by
  unfold I2c
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => BHB.MTP.LR2.hasDerivAt_SPpoly x)
    ((continuous_Ppoly.pow 2).intervalIntegrable 0 1), BHB.MTP.LR2.SPpoly_one, BHB.MTP.LR2.SPpoly_zero]
  norm_num

theorem Jc_val : Jc = 13 / 12 := by
  unfold Jc
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x => -dPpoly x ^ 3 / 3) (dPpoly x ^ 2) x := by
    intro x _
    refine (((hasDerivAt_dPpoly x).pow 3).neg.div_const 3).congr_deriv ?_
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_dPpoly.pow 2).intervalIntegrable 0 1)]
  unfold dPpoly
  norm_num

theorem cM_eq' : cM = cM' := by
  funext θ
  unfold cM cM'
  rw [P1c_val, I2c_val, Jc_val]
  ring

theorem cP_eq' : cP = cP' := by
  funext θ
  unfold cP cP'
  rw [P1c_val, Ic_val, I2c_val, Jc_val]
  ring

theorem c2_eq' : c2 = c2' := by
  funext θ
  unfold c2 c2'
  rw [P1c_val, Ic_val, Jc_val]
  ring

theorem leadPoly_eq' : BHB.MTP.leadPoly = leadPoly' := by
  funext L₀ ly
  unfold BHB.MTP.leadPoly leadPoly'
  rw [P1c_val, Ic_val, I2c_val, Jc_val]
  ring

theorem Xi_eq' : BHB.MTP.Xi = Xi' := by
  funext ly ε
  unfold BHB.MTP.Xi Xi'
  rw [P1c_val, Ic_val, I2c_val, Jc_val]
  push_cast
  ring

theorem kap_eq' : BHB.M2.kap = kap' := by
  funext i j
  unfold BHB.M2.kap kap'
  rw [P1c_val, I2c_val, Jc_val]
  norm_num

theorem GA2_eq' : BHB.MTP.AQ.GA2 = GA2' := by
  funext ly lam V v
  unfold BHB.MTP.AQ.GA2 GA2' ddPpoly
  push_cast
  ring

namespace LB
theorem continuous_Ppoly : Continuous Ppoly := Distinct67.WPCSrc.continuous_Ppoly
theorem continuous_dPpoly : Continuous dPpoly := Distinct67.WPCSrc.continuous_dPpoly
end LB

namespace LR1
theorem continuous_dPpoly : Continuous dPpoly := Distinct67.WPCSrc.continuous_dPpoly
end LR1

namespace DL
theorem continuous_dF (r : ℕ) : Continuous (BHB.M2.dF r) := by
  unfold BHB.M2.dF
  have h1 := Distinct67.WPCSrc.continuous_dPpoly
  have h2 := Distinct67.WPCSrc.continuous_Ppoly
  fun_prop
end DL

theorem Qr_zero (r : ℕ) : BHB.M2.Qr r 0 = 0 := by
  unfold BHB.M2.Qr
  rw [Ppoly_zero]
  ring

theorem contDiff_Qr (r : ℕ) : ContDiff ℝ 2 (BHB.M2.Qr r) := by
  have h : BHB.M2.Qr r = fun x => Ppoly x * (1 - x) ^ r := rfl
  rw [h]
  have := contDiff_Ppoly
  fun_prop

namespace DG
theorem contDiff_dF (r : ℕ) : ContDiff ℝ 1 (BHB.M2.dF r) := by
  have h : BHB.M2.dF r = fun u : ℝ =>
      -(dPpoly (1 - u)) * u ^ r + Ppoly (1 - u) * ((r : ℝ) * u ^ (r - 1)) := rfl
  rw [h]
  have h1 := contDiff_dPpoly
  have h2 : ContDiff ℝ 1 Ppoly := contDiff_Ppoly.of_le (by norm_num)
  fun_prop
end DG

namespace AQ
theorem contDiff_dPolyF (ly V : ℝ) :
    ContDiff ℝ 1 (fun v : ℝ => ((dPpoly ((V - v) / ly) : ℝ) : ℂ)) := by
  have h1 : ContDiff ℝ 1 (fun v : ℝ => (v : ℂ)) := Complex.ofRealCLM.contDiff
  exact h1.comp (contDiff_dPpoly.comp ((contDiff_const.sub contDiff_id).div_const ly))
end AQ

namespace LR2
open BHB.MTP

theorem continuous_dP_param (ly : ℝ) :
    Continuous (fun p : (ℂ × ℝ) × ℝ =>
      ((dPpoly ((p.1.2 - p.2) / ly) : ℝ) : ℂ) * exp (-p.1.1 * p.2)) := by
  have h := Distinct67.WPCSrc.continuous_dPpoly
  fun_prop

theorem continuous_dP_param' (ly : ℝ) :
    Continuous (fun p : (ℂ × ℝ) × ℝ =>
      ((dPpoly ((p.1.2 - p.2) / ly) : ℝ) : ℂ) * (-(p.2 : ℂ) * exp (-p.1.1 * p.2))) := by
  have h := Distinct67.WPCSrc.continuous_dPpoly
  fun_prop

theorem continuous_AAm' (ly : ℝ) (lam : ℂ) : Continuous (AAm ly lam) := by
  unfold AAm
  have h1 := Distinct67.WPCSrc.continuous_dPpoly
  have h2 := Distinct67.WPCSrc.continuous_Ppoly
  fun_prop

theorem hasDerivAt_inner (ly V : ℝ) (z : ℂ) :
    HasDerivAt (fun z : ℂ => ∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * exp (-z * v))
      (∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * (-(v : ℂ) * exp (-z * v))) z := by
  have hc := Distinct67.WPCSrc.continuous_dPpoly
  refine BHB.MTP.LR2.hasDerivAt_integral_param
    (f := fun z v => ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * exp (-z * v))
    (f' := fun z v => ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * (-(v : ℂ) * exp (-z * v)))
    ?_ ?_ ?_ 0 V z
  · show Continuous (fun p : ℂ × ℝ => ((dPpoly ((V - p.2) / ly) : ℝ) : ℂ) * exp (-p.1 * p.2))
    fun_prop
  · show Continuous (fun p : ℂ × ℝ =>
      ((dPpoly ((V - p.2) / ly) : ℝ) : ℂ) * (-(p.2 : ℂ) * exp (-p.1 * p.2)))
    fun_prop
  · intro z v
    have h1 : HasDerivAt (fun z : ℂ => -z * (v : ℂ)) (-1 * (v : ℂ)) z :=
      ((hasDerivAt_id' z).neg).mul_const (v : ℂ)
    have h := (h1.cexp).const_mul (((dPpoly ((V - v) / ly) : ℝ) : ℂ))
    exact h.congr_deriv (by ring)

theorem inner_one {ly : ℝ} (hly : ly ≠ 0) (V : ℝ) :
    (∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * 1)
      = ((ly * Ppoly (V / ly) : ℝ) : ℂ) := by
  simp only [mul_one]
  have hc := Distinct67.WPCSrc.continuous_dPpoly
  rw [BHB.MTP.LR2.integral_ofReal_eq (F := fun v => -ly * Ppoly ((V - v) / ly))
    (f := fun v => dPpoly ((V - v) / ly))
    (fun v => ((BHB.MTP.LR2.hasDerivAt_comp_sub_div ly V v (hasDerivAt_Ppoly _)).const_mul
      (-ly)).congr_deriv (by field_simp))
    (by fun_prop)]
  congr 1
  rw [sub_self, sub_zero, zero_div, Ppoly_zero]
  ring

theorem inner_id {ly : ℝ} (hly : ly ≠ 0) (V : ℝ) :
    (∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * (v : ℂ))
      = ((ly ^ 2 * PPpoly (V / ly) : ℝ) : ℂ) := by
  simp only [← Complex.ofReal_mul]
  have hc := Distinct67.WPCSrc.continuous_dPpoly
  have hd : ∀ v : ℝ, HasDerivAt
      (fun v => -ly * v * Ppoly ((V - v) / ly) - ly ^ 2 * PPpoly ((V - v) / ly))
      (dPpoly ((V - v) / ly) * v) v := by
    intro v
    have h1 := ((hasDerivAt_id' v).const_mul (-ly)).mul
      (BHB.MTP.LR2.hasDerivAt_comp_sub_div ly V v (hasDerivAt_Ppoly ((V - v) / ly)))
    have h2 := (BHB.MTP.LR2.hasDerivAt_comp_sub_div ly V v
      (hasDerivAt_PPpoly ((V - v) / ly))).const_mul (ly ^ 2)
    refine (h1.sub h2).congr_deriv ?_
    field_simp
    ring
  rw [BHB.MTP.LR2.integral_ofReal_eq hd (by fun_prop)]
  congr 1
  rw [sub_self, sub_zero, zero_div, Ppoly_zero, PPpoly_zero]
  ring

end LR2

end Distinct67.WPCSrc
end
end Src_Distinct67_WPC_SrcBasic

section Src_Distinct67_WPC_Tap

open MeasureTheory
open scoped BigOperators Real

noncomputable section

namespace Distinct67.WPC

structure Tap where
  P : Polynomial ℝ
  zero : P.eval 0 = 0
  mem : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ P.eval x ∧ P.eval x ≤ 1
  dmem : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ P.derivative.eval x ∧ P.derivative.eval x ≤ 3 / 2
  ddmem : ∀ x ∈ Set.Icc (0 : ℝ) 1, |P.derivative.derivative.eval x| ≤ 1

theorem poly_contDiff (p : Polynomial ℝ) (n : WithTop ℕ∞) : ContDiff ℝ n (fun x : ℝ => p.eval x) := by
  have h := Polynomial.contDiff_aeval (𝕜 := ℝ) p n
  simpa [Polynomial.coe_aeval_eq_eval] using h

theorem poly_hasDerivAt_integral (f : ℝ → ℝ) (hf : Continuous f) (x : ℝ) :
    HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, f t) (f x) x :=
  (hf.integral_hasStrictDerivAt 0 x).hasDerivAt

end Distinct67.WPC

set_option Elab.async false

open Distinct67.WPC

gt_def BHB.Ppoly := fun g x => g.P.eval x
gt_def BHB.MT.dPpoly := fun g x => g.P.derivative.eval x
gt_def Distinct67.WPCSrc.ddPpoly := fun g x => g.P.derivative.derivative.eval x
gt_def BHB.MT.PPpoly := fun g x => ∫ t in (0 : ℝ)..x, g.P.eval t
gt_def BHB.MTP.LR2.SPpoly := fun g x => ∫ t in (0 : ℝ)..x, g.P.eval t ^ 2

gt_theorem BHB.MT.Ppoly_zero := fun g => g.zero
gt_theorem BHB.MT.Ppoly_mem := fun g _ h0 h1 => g.mem _ ⟨h0, h1⟩
gt_theorem BHB.Red.BD.Ppoly_mem_Icc := fun g _ h0 h1 => g.mem _ ⟨h0, h1⟩
gt_theorem BHB.Arith.Asm.Ppoly_mem_Icc := fun g _ h0 h1 => g.mem _ ⟨h0, h1⟩
gt_theorem BHB.MT.dPpoly_mem := fun g _ h0 h1 => g.dmem _ ⟨h0, h1⟩
gt_theorem Distinct67.WPCSrc.abs_ddPpoly_le := fun g _ h0 h1 => g.ddmem _ ⟨h0, h1⟩
gt_theorem BHB.MT.hasDerivAt_Ppoly := fun g x => Polynomial.hasDerivAt g.P x
gt_theorem Distinct67.WPCSrc.hasDerivAt_dPpoly' := fun g x => Polynomial.hasDerivAt g.P.derivative x
gt_theorem BHB.MT.contDiff_Ppoly := fun g => poly_contDiff g.P 2
gt_theorem Distinct67.WPCSrc.contDiff_dPpoly := fun g => poly_contDiff g.P.derivative 1
gt_theorem Distinct67.WPCSrc.continuous_ddPpoly := fun g => g.P.derivative.derivative.continuous
gt_theorem BHB.MT.PPpoly_zero := fun _ => intervalIntegral.integral_same
gt_theorem BHB.MT.hasDerivAt_PPpoly := fun g x => poly_hasDerivAt_integral _ g.P.continuous x
gt_theorem BHB.MTP.LR2.SPpoly_zero := fun _ => intervalIntegral.integral_same
gt_theorem BHB.MTP.LR2.hasDerivAt_SPpoly := fun g x =>
  poly_hasDerivAt_integral (fun t => g.P.eval t ^ 2) (g.P.continuous.pow 2) x

#gt_transport Distinct67.WPCSrc.P1c Distinct67.WPCSrc.Ic Distinct67.WPCSrc.I2c Distinct67.WPCSrc.Jc
  Distinct67.WPCSrc.cM' Distinct67.WPCSrc.cP' Distinct67.WPCSrc.c2' Distinct67.WPCSrc.leadPoly'
  Distinct67.WPCSrc.Xi' Distinct67.WPCSrc.kap' Distinct67.WPCSrc.GA2'

gt_def BHB.cM := Distinct67.WPC.Distinct67.WPCSrc.cM'
gt_def BHB.cP := Distinct67.WPC.Distinct67.WPCSrc.cP'
gt_def BHB.c2 := Distinct67.WPC.Distinct67.WPCSrc.c2'
gt_def BHB.MTP.leadPoly := Distinct67.WPC.Distinct67.WPCSrc.leadPoly'
gt_def BHB.MTP.Xi := Distinct67.WPC.Distinct67.WPCSrc.Xi'
gt_def BHB.M2.kap := Distinct67.WPC.Distinct67.WPCSrc.kap'
gt_def BHB.MTP.AQ.GA2 := Distinct67.WPC.Distinct67.WPCSrc.GA2'

gt_theorem Distinct67.WPCSrc.cM_eq' := fun _ => rfl
gt_theorem Distinct67.WPCSrc.cP_eq' := fun _ => rfl
gt_theorem Distinct67.WPCSrc.c2_eq' := fun _ => rfl
gt_theorem Distinct67.WPCSrc.leadPoly_eq' := fun _ => rfl
gt_theorem Distinct67.WPCSrc.Xi_eq' := fun _ => rfl
gt_theorem Distinct67.WPCSrc.kap_eq' := fun _ => rfl
gt_theorem Distinct67.WPCSrc.GA2_eq' := fun _ => rfl

#gt_transport Distinct67.WPCSrc.LB.continuous_Ppoly Distinct67.WPCSrc.LB.continuous_dPpoly
  Distinct67.WPCSrc.LR1.continuous_dPpoly Distinct67.WPCSrc.DL.continuous_dF Distinct67.WPCSrc.Qr_zero
  Distinct67.WPCSrc.contDiff_Qr Distinct67.WPCSrc.DG.contDiff_dF Distinct67.WPCSrc.AQ.contDiff_dPolyF
  Distinct67.WPCSrc.LR2.continuous_dP_param Distinct67.WPCSrc.LR2.continuous_dP_param'
  Distinct67.WPCSrc.LR2.continuous_AAm' Distinct67.WPCSrc.LR2.hasDerivAt_inner Distinct67.WPCSrc.LR2.inner_one
  Distinct67.WPCSrc.LR2.inner_id

gt_theorem BHB.MTP.LB.continuous_Ppoly := Distinct67.WPC.Distinct67.WPCSrc.LB.continuous_Ppoly
gt_theorem BHB.MTP.LB.continuous_dPpoly := Distinct67.WPC.Distinct67.WPCSrc.LB.continuous_dPpoly
gt_theorem BHB.MTP.LR1.continuous_dPpoly := Distinct67.WPC.Distinct67.WPCSrc.LR1.continuous_dPpoly
gt_theorem BHB.M2.DL.continuous_dF := Distinct67.WPC.Distinct67.WPCSrc.DL.continuous_dF
gt_theorem BHB.M2.Qr_zero := Distinct67.WPC.Distinct67.WPCSrc.Qr_zero
gt_theorem BHB.M2.contDiff_Qr := Distinct67.WPC.Distinct67.WPCSrc.contDiff_Qr
gt_theorem BHB.M2.DG.contDiff_dF := Distinct67.WPC.Distinct67.WPCSrc.DG.contDiff_dF
gt_theorem BHB.MTP.AQ.contDiff_dPolyF := Distinct67.WPC.Distinct67.WPCSrc.AQ.contDiff_dPolyF
gt_theorem BHB.MTP.LR2.continuous_dP_param := Distinct67.WPC.Distinct67.WPCSrc.LR2.continuous_dP_param
gt_theorem BHB.MTP.LR2.continuous_dP_param' := Distinct67.WPC.Distinct67.WPCSrc.LR2.continuous_dP_param'
gt_theorem BHB.MTP.LR2.continuous_AAm' := Distinct67.WPC.Distinct67.WPCSrc.LR2.continuous_AAm'
gt_theorem BHB.MTP.LR2.hasDerivAt_inner := Distinct67.WPC.Distinct67.WPCSrc.LR2.hasDerivAt_inner
gt_theorem BHB.MTP.LR2.inner_one := Distinct67.WPC.Distinct67.WPCSrc.LR2.inner_one
gt_theorem BHB.MTP.LR2.inner_id := Distinct67.WPC.Distinct67.WPCSrc.LR2.inner_id
end
end Src_Distinct67_WPC_Tap

section Src_Distinct67_WPC_SrcAQ

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

noncomputable section

namespace Distinct67.WPCSrc

open BHB BHB.MT BHB.MTP

namespace AQ

theorem hasDerivAt_dPolyC' (ly V v : ℝ) :
    HasDerivAt (fun v : ℝ => ((-(dPpoly ((V - v) / ly) / ly) : ℝ) : ℂ))
      (((ddPpoly ((V - v) / ly) / ly ^ 2) : ℝ) : ℂ) v := by
  have h1 : HasDerivAt (fun v : ℝ => (V - v) / ly) (-1 / ly) v := by
    have := ((hasDerivAt_id' v).const_sub V).div_const ly
    simpa using this
  have h2 := (hasDerivAt_dPpoly' ((V - v) / ly)).comp v h1
  have h3 := ((h2.div_const ly).neg).ofReal_comp
  refine h3.congr_deriv ?_
  push_cast
  ring

theorem hasDerivAt_dPolyF' (ly V v : ℝ) :
    HasDerivAt (fun v : ℝ => ((dPpoly ((V - v) / ly) : ℝ) : ℂ))
      (((-(ddPpoly ((V - v) / ly)) / ly) : ℝ) : ℂ) v := by
  have h1 : HasDerivAt (fun v : ℝ => (V - v) / ly) (-1 / ly) v := by
    have := ((hasDerivAt_id' v).const_sub V).div_const ly
    simpa using this
  have h2 := ((hasDerivAt_dPpoly' ((V - v) / ly)).comp v h1).ofReal_comp
  refine h2.congr_deriv ?_
  push_cast
  ring

theorem hasDerivAt_GA1 (ly : ℝ) (lam : ℂ) (V v : ℝ) :
    HasDerivAt (BHB.MTP.AQ.GA1 ly lam V) (BHB.MTP.AQ.GA2 ly lam V v) v := by
  have h1 := ((BHB.MTP.AQ.hasDerivAt_expNeg lam v).const_mul (-lam)).mul
    (BHB.MTP.AQ.hasDerivAt_PolyC ly V v)
  have h2 := (BHB.MTP.AQ.hasDerivAt_expNeg lam v).mul (hasDerivAt_dPolyC' ly V v)
  have h := h1.add h2
  have e : BHB.MTP.AQ.GA1 ly lam V = (fun v : ℝ =>
      -lam * exp (-lam * (v : ℂ)) * ((Ppoly ((V - v) / ly) : ℝ) : ℂ)
        + exp (-lam * (v : ℂ)) * ((-(dPpoly ((V - v) / ly) / ly) : ℝ) : ℂ)) := rfl
  rw [e]
  refine h.congr_deriv ?_
  rw [GA2_eq']
  unfold GA2'
  push_cast
  ring

theorem deriv_GA1 (ly : ℝ) (lam : ℂ) (V : ℝ) :
    deriv (BHB.MTP.AQ.GA1 ly lam V) = BHB.MTP.AQ.GA2 ly lam V :=
  funext fun v => (hasDerivAt_GA1 ly lam V v).deriv

theorem Ppoly_C2_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1,
    |Ppoly x| + |deriv Ppoly x| + |deriv (deriv Ppoly) x| ≤ 4 := by
  intro x hx
  obtain ⟨h0, h1⟩ := Ppoly_mem hx.1 hx.2
  obtain ⟨h2, h3⟩ := dPpoly_mem hx.1 hx.2
  have e2 := abs_ddPpoly_le hx.1 hx.2
  rw [deriv_Ppoly, deriv_dPpoly', abs_of_nonneg h0, abs_of_nonneg h2]
  linarith

end AQ

theorem GA_facts {ly : ℝ} (hly : 0 < ly) {lam : ℂ} (hlam : ‖lam‖ * ly ≤ 1 / 10) {V : ℝ}
    (hV : V ∈ Set.Icc 0 ly) :
    ContDiff ℝ 2 (GA ly lam V) ∧ GA ly lam V V = 0 ∧ -(deriv (GA ly lam V) 0) = AAm ly lam V ∧
    ‖deriv (GA ly lam V) 0‖ ≤ 2 / ly ∧
    ∀ v ∈ Set.Icc 0 V, ‖deriv (deriv (GA ly lam V)) v‖ ≤ 2 / ly ^ 2 := by
  have hlamn : ‖lam‖ ≤ (1 / 10) / ly := by
    rw [le_div_iff₀ hly]
    exact hlam
  have hx : ∀ v ∈ Set.Icc 0 V, 0 ≤ (V - v) / ly ∧ (V - v) / ly ≤ 1 := by
    intro v hv
    refine ⟨div_nonneg (by linarith [hv.2]) hly.le, ?_⟩
    rw [div_le_one hly]
    linarith [hv.1, hV.2]
  have e0 : BHB.MTP.AQ.GA1 ly lam V 0 = -(AAm ly lam V) := by
    unfold BHB.MTP.AQ.GA1 AAm
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_zero]
    push_cast
    ring
  refine ⟨BHB.MTP.AQ.contDiff_GA ly lam V, ?_, ?_, ?_, ?_⟩
  · unfold GA
    rw [sub_self, zero_div, Ppoly_zero]
    simp
  · rw [BHB.MTP.AQ.deriv_GA, e0, neg_neg]
  · rw [BHB.MTP.AQ.deriv_GA, e0, norm_neg]
    obtain ⟨hx0, hx1⟩ := hx 0 ⟨le_rfl, hV.1⟩
    rw [sub_zero] at hx0 hx1
    obtain ⟨hP0, hP1⟩ := Ppoly_mem hx0 hx1
    obtain ⟨hd0, hd1⟩ := dPpoly_mem hx0 hx1
    unfold AAm
    have h1 : ‖((dPpoly (V / ly) / ly : ℝ) : ℂ)‖ ≤ (3 / 2) / ly := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hd0 hly.le)]
      exact div_le_div_of_nonneg_right hd1 hly.le
    have h2 : ‖lam * ((Ppoly (V / ly) : ℝ) : ℂ)‖ ≤ (1 / 10) / ly := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hP0]
      calc ‖lam‖ * Ppoly (V / ly) ≤ ‖lam‖ * 1 := mul_le_mul_of_nonneg_left hP1 (norm_nonneg _)
        _ ≤ (1 / 10) / ly := by rw [mul_one]; exact hlamn
    refine (norm_add_le _ _).trans ?_
    have : (3 / 2) / ly + (1 / 10) / ly ≤ 2 / ly := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) hly.le
    linarith
  · intro v hv
    rw [BHB.MTP.AQ.deriv_GA, AQ.deriv_GA1, GA2_eq']
    obtain ⟨hx0, hx1⟩ := hx v hv
    obtain ⟨hP0, hP1⟩ := Ppoly_mem hx0 hx1
    obtain ⟨hd0, hd1⟩ := dPpoly_mem hx0 hx1
    have hdd := abs_ddPpoly_le hx0 hx1
    unfold GA2'
    have hE := BHB.MTP.AQ.norm_expNeg_le hlam hv.1 (hv.2.trans hV.2)
    have hly2 : 0 < ly ^ 2 := by positivity
    have h1 : ‖lam ^ 2 * ((Ppoly ((V - v) / ly) : ℝ) : ℂ)‖ ≤ (1 / 100) / ly ^ 2 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hP0]
      have : ‖lam‖ ^ 2 ≤ ((1 / 10) / ly) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlamn 2
      calc ‖lam‖ ^ 2 * Ppoly ((V - v) / ly) ≤ ((1 / 10) / ly) ^ 2 * 1 :=
            mul_le_mul this hP1 hP0 (by positivity)
        _ = (1 / 100) / ly ^ 2 := by rw [mul_one, div_pow]; norm_num
    have h2 : ‖2 * lam * ((dPpoly ((V - v) / ly) / ly : ℝ) : ℂ)‖ ≤ (3 / 10) / ly ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hd0 hly.le)]
      have h3 : dPpoly ((V - v) / ly) / ly ≤ (3 / 2) / ly :=
        div_le_div_of_nonneg_right hd1 hly.le
      have h4 : ‖(2 : ℂ)‖ * ‖lam‖ ≤ 2 * ((1 / 10) / ly) := by
        rw [Complex.norm_ofNat]
        linarith
      calc ‖(2 : ℂ)‖ * ‖lam‖ * (dPpoly ((V - v) / ly) / ly)
          ≤ 2 * ((1 / 10) / ly) * ((3 / 2) / ly) :=
            mul_le_mul h4 h3 (div_nonneg hd0 hly.le) (by positivity)
        _ = (3 / 10) / ly ^ 2 := by ring
    have h3 : ‖((ddPpoly ((V - v) / ly) / ly ^ 2 : ℝ) : ℂ)‖ ≤ 1 / ly ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hly2]
      exact div_le_div_of_nonneg_right hdd hly2.le
    have h4 : ‖lam ^ 2 * ((Ppoly ((V - v) / ly) : ℝ) : ℂ)
        + 2 * lam * ((dPpoly ((V - v) / ly) / ly : ℝ) : ℂ)
          + ((ddPpoly ((V - v) / ly) / ly ^ 2 : ℝ) : ℂ)‖
        ≤ (131 / 100) / ly ^ 2 := by
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
      have : (1 / 100) / ly ^ 2 + (3 / 10) / ly ^ 2 + 1 / ly ^ 2 = (131 / 100) / ly ^ 2 := by
        ring
      linarith
    rw [norm_mul]
    calc ‖exp (-lam * (v : ℂ))‖ * ‖lam ^ 2 * ((Ppoly ((V - v) / ly) : ℝ) : ℂ)
        + 2 * lam * ((dPpoly ((V - v) / ly) / ly : ℝ) : ℂ)
          + ((ddPpoly ((V - v) / ly) / ly ^ 2 : ℝ) : ℂ)‖
        ≤ (10 / 9) * ((131 / 100) / ly ^ 2) :=
          mul_le_mul hE h4 (norm_nonneg _) (by norm_num)
      _ ≤ 2 / ly ^ 2 := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (by norm_num) hly2.le

namespace LB

theorem hasDerivAt_AAm' (ly : ℝ) (lam : ℂ) (V : ℝ) :
    HasDerivAt (AAm ly lam)
      (((ddPpoly (V / ly) / ly / ly : ℝ) : ℂ) + lam * ((dPpoly (V / ly) / ly : ℝ) : ℂ)) V := by
  have h1 : HasDerivAt (fun V : ℝ => dPpoly (V / ly) / ly) (ddPpoly (V / ly) / ly / ly) V :=
    (BHB.MTP.LR2.hasDerivAt_comp_div ly V (hasDerivAt_dPpoly' (V / ly))).div_const ly
  have h2 := BHB.MTP.LR2.hasDerivAt_comp_div ly V (hasDerivAt_Ppoly (V / ly))
  have hfun : AAm ly lam = fun V : ℝ =>
      ((dPpoly (V / ly) / ly : ℝ) : ℂ) + lam * ((Ppoly (V / ly) : ℝ) : ℂ) := rfl
  rw [hfun]
  exact h1.ofReal_comp.fun_add (h2.ofReal_comp.const_mul lam)

def Fn (ly : ℝ) (x : ℝ) : ℂ := ((dPpoly (-x / ly) : ℝ) : ℂ)

theorem hasDerivAt_Fn (ly x : ℝ) :
    HasDerivAt (Fn ly) (((ddPpoly (-x / ly) * (-1 / ly) : ℝ)) : ℂ) x := by
  have h1 : HasDerivAt (fun x : ℝ => -x / ly) (-1 / ly) x := ((hasDerivAt_id' x).neg).div_const ly
  exact ((hasDerivAt_dPpoly' (-x / ly)).comp x h1).ofReal_comp

theorem contDiff_Fn (ly : ℝ) : ContDiff ℝ 1 (Fn ly) := by
  have h1 : ContDiff ℝ 1 (fun v : ℝ => (v : ℂ)) := Complex.ofRealCLM.contDiff
  exact h1.comp (contDiff_dPpoly.comp (contDiff_neg.div_const ly))

theorem inner_eq_Jfun (ly : ℝ) (k : ℝ → ℂ) :
    (fun V : ℝ => ∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * k v)
      = (BHB.MTP.Jfun (Fn ly) k 0) ∘ (fun V => -V) := by
  funext V
  simp only [Function.comp, BHB.MTP.Jfun]
  rw [show (0 : ℝ) - -V = V by ring]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [Fn]
  rw [show -(-V + u) / ly = (V - u) / ly by ring]

theorem hasDerivAt_inner' (ly : ℝ) {k : ℝ → ℂ} (hk : Continuous k) (V : ℝ) :
    HasDerivAt (fun V : ℝ => ∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * k v)
      (((dPpoly 0 : ℝ) : ℂ) * k V
        + ((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, ((ddPpoly ((V - v) / ly) : ℝ) : ℂ) * k v) V := by
  have hJ := BHB.MTP.hasDerivAt_Jfun (contDiff_Fn ly) hk 0 (-V)
  have hcomp := hJ.scomp V (hasDerivAt_neg V)
  rw [inner_eq_Jfun]
  refine hcomp.congr_deriv ?_
  rw [show (0 : ℝ) - -V = V by ring, neg_one_smul]
  have hd : ∀ x, deriv (Fn ly) x = (((ddPpoly (-x / ly) * (-1 / ly) : ℝ)) : ℂ) :=
    fun x => (hasDerivAt_Fn ly x).deriv
  simp only [hd]
  have hi : (∫ u in (0 : ℝ)..V, ((ddPpoly (-(-V + u) / ly) * (-1 / ly) : ℝ) : ℂ) * k u)
      = ((-1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, ((ddPpoly ((V - v) / ly) : ℝ) : ℂ) * k v := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    show ((ddPpoly (-(-V + u) / ly) * (-1 / ly) : ℝ) : ℂ) * k u
      = ((-1 / ly : ℝ) : ℂ) * (((ddPpoly ((V - u) / ly) : ℝ) : ℂ) * k u)
    rw [show -(-V + u) / ly = (V - u) / ly by ring]
    push_cast
    ring
  rw [hi]
  simp only [Fn, neg_zero, zero_div]
  push_cast
  ring

theorem contDiff_inner (ly : ℝ) {k : ℝ → ℂ} (hk : Continuous k) :
    ContDiff ℝ 1 (fun V : ℝ => ∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * k v) := by
  rw [inner_eq_Jfun]
  exact (BHB.MTP.contDiff_Jfun (contDiff_Fn ly) hk 0).comp contDiff_neg

theorem hasDerivAt_QQm' (ly : ℝ) (ε α ν β w : ℂ) (V : ℝ) :
    HasDerivAt (QQm ly ε α ν β w)
      (((1 / ly : ℝ) : ℂ) * (((ddPpoly (V / ly) / ly : ℝ) : ℂ)
        + (((dPpoly 0 : ℝ) : ℂ) * Dker ε α ν β w V
          + ((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V,
              ((ddPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v))) V := by
  have h1 := (BHB.MTP.LR2.hasDerivAt_comp_div ly V (hasDerivAt_dPpoly' (V / ly))).ofReal_comp
  have h2 := hasDerivAt_inner' ly (BHB.MTP.continuous_Dker ε α ν β w) V
  have hfun : QQm ly ε α ν β w = fun V : ℝ => ((1 / ly : ℝ) : ℂ) * ((dPpoly (V / ly) : ℝ)
      + ∫ v in (0 : ℝ)..V, (dPpoly ((V - v) / ly) : ℝ) * Dker ε α ν β w v) := rfl
  rw [hfun]
  exact (h1.add h2).const_mul _

end LB

theorem contDiff_AAm (ly : ℝ) (lam : ℂ) : ContDiff ℝ 1 (AAm ly lam) := by
  have h1 : ContDiff ℝ 1 (fun v : ℝ => (v : ℂ)) := Complex.ofRealCLM.contDiff
  have hd : ContDiff ℝ 1 (fun V : ℝ => dPpoly (V / ly) / ly) :=
    (contDiff_dPpoly.comp (contDiff_id.div_const ly)).div_const ly
  have hp : ContDiff ℝ 1 (fun V : ℝ => Ppoly (V / ly)) :=
    (contDiff_Ppoly.of_le (by norm_num)).comp (contDiff_id.div_const ly)
  have hfun : AAm ly lam = fun V : ℝ =>
      ((dPpoly (V / ly) / ly : ℝ) : ℂ) + lam * ((Ppoly (V / ly) : ℝ) : ℂ) := rfl
  rw [hfun]
  exact (h1.comp hd).add (contDiff_const.mul (h1.comp hp))

theorem norm_deriv_AAm_le {ly : ℝ} (hly : 1 ≤ ly) {lam : ℂ} (hlam : ‖lam‖ * ly ≤ 1) {V : ℝ}
    (hV : V ∈ Set.Icc 0 ly) : ‖deriv (AAm ly lam) V‖ ≤ 3 / ly ^ 2 := by
  have hly0 : 0 < ly := by linarith
  obtain ⟨hx0, hx1⟩ := BHB.MTP.LB.div_mem hly0 hV
  obtain ⟨hd0, hd1⟩ := dPpoly_mem hx0 hx1
  have hdd := abs_ddPpoly_le hx0 hx1
  have hlam' : ‖lam‖ ≤ 1 / ly := by
    rw [le_div_iff₀ hly0]
    exact hlam
  rw [(LB.hasDerivAt_AAm' ly lam V).deriv]
  have h1 : ‖((ddPpoly (V / ly) / ly / ly : ℝ) : ℂ)‖ ≤ 1 / ly ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, div_div, abs_div, abs_of_pos (by positivity : 0 < ly * ly),
      ← sq]
    exact div_le_div_of_nonneg_right hdd (by positivity)
  have h2 : ‖lam * ((dPpoly (V / ly) / ly : ℝ) : ℂ)‖ ≤ 3 / 2 / ly ^ 2 := by
    rw [norm_mul, Complex.norm_of_nonneg (div_nonneg hd0 hly0.le)]
    calc ‖lam‖ * (dPpoly (V / ly) / ly) ≤ 1 / ly * (3 / 2 / ly) :=
          mul_le_mul hlam' (div_le_div_of_nonneg_right hd1 hly0.le)
            (div_nonneg hd0 hly0.le) (by positivity)
      _ = 3 / 2 / ly ^ 2 := by
          field_simp
  have h3 : (1 : ℝ) / ly ^ 2 + 3 / 2 / ly ^ 2 ≤ 3 / ly ^ 2 := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans h3)

theorem contDiff_QQm (ly : ℝ) (ε α ν β w : ℂ) : ContDiff ℝ 1 (QQm ly ε α ν β w) := by
  have h1 : ContDiff ℝ 1 (fun v : ℝ => (v : ℂ)) := Complex.ofRealCLM.contDiff
  have hd : ContDiff ℝ 1 (fun V : ℝ => ((dPpoly (V / ly) : ℝ) : ℂ)) :=
    h1.comp (contDiff_dPpoly.comp (contDiff_id.div_const ly))
  have hI := LB.contDiff_inner ly (BHB.MTP.continuous_Dker ε α ν β w)
  have hfun : QQm ly ε α ν β w = fun V : ℝ => ((1 / ly : ℝ) : ℂ) * ((dPpoly (V / ly) : ℝ)
      + ∫ v in (0 : ℝ)..V, (dPpoly ((V - v) / ly) : ℝ) * Dker ε α ν β w v) := rfl
  rw [hfun]
  exact contDiff_const.mul (hd.add hI)

theorem norm_deriv_QQm_le {ρ ly : ℝ} (hly : 1 ≤ ly) (hρ : 0 < ρ) (hρly : ρ * ly ≤ 1 / 100)
    {ε α ν β w : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ)
    (hw : ‖w‖ ≤ ρ) {V : ℝ} (hV : V ∈ Set.Icc 0 ly) :
    ‖deriv (QQm ly ε α ν β w) V‖ ≤ 2 / ly ^ 2 := by
  have hly0 : 0 < ly := by linarith
  have ht0 : (0 : ℝ) ≤ 1 / ly := by positivity
  obtain ⟨hx0, hx1⟩ := BHB.MTP.LB.div_mem hly0 hV
  have hdd := abs_ddPpoly_le hx0 hx1
  obtain ⟨hz0, hz1⟩ := dPpoly_mem (le_refl (0 : ℝ)) zero_le_one
  have hDV : ‖Dker ε α ν β w V‖ ≤ 20 * ρ := norm_Dker_le hρ hρly hε hα hν hβ hw hV
  have hρV : ρ * V ≤ 1 / 100 := (mul_le_mul_of_nonneg_left hV.2 hρ.le).trans hρly
  have hρ' : ρ ≤ 1 / 100 * (1 / ly) := by
    rw [← div_eq_mul_one_div, le_div_iff₀ hly0]
    exact hρly
  have hI0 : ‖∫ v in (0 : ℝ)..V, ((ddPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v‖
      ≤ 20 * ρ * V := by
    have h : ‖∫ v in (0 : ℝ)..V, ((ddPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v‖
        ≤ 1 * (20 * ρ) * |V - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
      rw [Set.uIoc_of_le hV.1] at hv
      have hy0 : 0 ≤ (V - v) / ly := div_nonneg (by linarith [hv.2]) hly0.le
      have hy1 : (V - v) / ly ≤ 1 := (div_le_one hly0).2 (by linarith [hv.1, hV.2])
      have he := abs_ddPpoly_le hy0 hy1
      have hDv : ‖Dker ε α ν β w v‖ ≤ 20 * ρ :=
        norm_Dker_le hρ hρly hε hα hν hβ hw ⟨hv.1.le, hv.2.trans hV.2⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul he hDv (norm_nonneg _) (by norm_num)
    rw [sub_zero, abs_of_nonneg hV.1] at h
    linarith
  rw [(LB.hasDerivAt_QQm' ly ε α ν β w V).deriv]
  have h1 : ‖((ddPpoly (V / ly) / ly : ℝ) : ℂ)‖ ≤ 1 / ly := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hly0]
    exact div_le_div_of_nonneg_right hdd hly0.le
  have h2 : ‖((dPpoly 0 : ℝ) : ℂ) * Dker ε α ν β w V‖ ≤ 3 / 2 * (20 * ρ) := by
    rw [norm_mul, Complex.norm_of_nonneg hz0]
    exact mul_le_mul hz1 hDV (norm_nonneg _) (by norm_num)
  have h3 : ‖((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V,
        ((ddPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v‖ ≤ 1 / ly * (20 * ρ * V) := by
    rw [norm_mul, Complex.norm_of_nonneg ht0]
    exact mul_le_mul_of_nonneg_left hI0 ht0
  have h4 : 1 / ly * (20 * ρ * V) ≤ 1 / ly * (20 / 100) :=
    mul_le_mul_of_nonneg_left (by linarith) ht0
  have hsum : ‖((ddPpoly (V / ly) / ly : ℝ) : ℂ) + (((dPpoly 0 : ℝ) : ℂ) * Dker ε α ν β w V
      + ((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V,
          ((ddPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v)‖ ≤ 2 * (1 / ly) := by
    refine (norm_add_le _ _).trans ?_
    have h23 := norm_add_le (((dPpoly 0 : ℝ) : ℂ) * Dker ε α ν β w V)
      (((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, ((ddPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v)
    linarith
  rw [norm_mul, Complex.norm_of_nonneg ht0]
  calc 1 / ly * ‖((ddPpoly (V / ly) / ly : ℝ) : ℂ) + (((dPpoly 0 : ℝ) : ℂ) * Dker ε α ν β w V
        + ((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V,
            ((ddPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v)‖
      ≤ 1 / ly * (2 * (1 / ly)) := mul_le_mul_of_nonneg_left hsum ht0
    _ = 2 / ly ^ 2 := by ring

theorem QQn_asymp {C₀ : ℝ} (hM : MobiusHyp C₀) : ∃ C y₀ : ℝ, 0 ≤ C ∧ ∀ y ≥ y₀, ∀ ρ : ℝ, 0 < ρ →
    ρ * Real.log y ≤ 1 / 100 → ∀ ε α ν β w : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ →
    ‖w‖ ≤ ρ → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ y →
    ‖QQn y ε α ν β w n
        - (((n : ℝ) / φ n : ℝ) : ℂ) * QQm (Real.log y) ε α ν β w (Real.log (y / n))‖
      ≤ C * (mobiusF (1 / 32) n
            * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2)
          + (n : ℝ) / φ n * (1 + varpi n) * ρ / Real.log y) := by
  obtain ⟨A, hA⟩ := LLsum_asymp hM
  obtain ⟨Kd, hKd⟩ := norm_delta_le
  obtain ⟨Cd, hCd0, hCd⟩ := sum_delta_le Kd
  obtain ⟨Cp, hCp0, hCp⟩ := pert_sum
  have hA0 : 0 ≤ |A| := abs_nonneg A
  refine ⟨4 * |A| * (1 + 2 * Cd) + 5 / 2 * Cp, 3, by positivity, ?_⟩
  intro y hy ρ hρ hρly ε α ν β w hε hα hν hβ hw n hn hny

  have hy0 : 0 < y := by linarith
  have hy1 : (1 : ℝ) < y := by linarith
  have hy2 : (2 : ℝ) ≤ y := by linarith
  have hly1 : 1 ≤ Real.log y := by
    have h := Real.exp_one_lt_d9
    have h' : Real.exp 1 ≤ y := by linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log y := Real.log_le_log (Real.exp_pos 1) h'
  have hly : 0 < Real.log y := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hz : 1 ≤ y / n := (one_le_div hn0).mpr hny
  have hz0 : 0 < y / n := by linarith
  have hV0 : 0 ≤ Real.log (y / n) := Real.log_nonneg hz
  have hVly : Real.log (y / n) ≤ Real.log y :=
    Real.log_le_log hz0 (div_le_self hy0.le (by exact_mod_cast hn))
  have hN1 : 1 ≤ ⌊y / n⌋₊ := Nat.le_floor (by exact_mod_cast hz)
  have hρl : ρ / Real.log y ≤ 1 / Real.log y ^ 2 := by
    rw [div_le_div_iff₀ hly (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hρly hly.le]
  have hFn0 : 0 < mobiusF (1 / 32) n := mobiusF_pos (by norm_num) n
  have hr0 : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) := Real.rpow_nonneg (div_nonneg hn0.le hy0.le) _
  have hrz : ((n : ℝ) / y) ^ (1 / 32 : ℝ) * (y / n) ^ (1 / 32 : ℝ) = 1 := by
    rw [← Real.mul_rpow (div_nonneg hn0.le hy0.le) hz0.le, div_mul_div_comm, mul_comm (n : ℝ) y,
      div_self (by positivity), Real.one_rpow]
  have hly2 : 0 ≤ 1 / Real.log y ^ 2 := div_nonneg zero_le_one (pow_nonneg hly.le 2)
  have hrl : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y := div_nonneg hr0 hly.le
  have hc0 : 0 ≤ (n : ℝ) / φ n := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hl0 : 0 ≤ 1 / Real.log y := div_nonneg zero_le_one hly.le
  have hvar := AQ.varpi_nonneg n

  have hdl : ∀ p : ℕ, p.Prime → Real.log p ≤ Real.log y →
      0 ≤ ‖1 - taup ε α ν β w p‖ ∧ ‖1 - taup ε α ν β w p‖ ≤ Kd * ρ * Real.log p := by
    intro p hp hpl
    exact ⟨norm_nonneg _, hKd ρ p hp hρ ((mul_le_mul_of_nonneg_left hpl hρ.le).trans hρly)
      ε α ν β w hε hα hν hβ hw⟩
  obtain ⟨hT0, hT1⟩ := hCd (Real.log y) ρ (y / n) hly1 hρ hρly hz hVly
    (fun p => ‖1 - taup ε α ν β w p‖) hdl
  have hsub : (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n)
      ⊆ (Finset.Icc 1 ⌊y / n⌋₊).filter Squarefree := by
    intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, hq.2.1⟩
  have hS0 : ∑ q ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
      (∏ p ∈ q.primeFactors, ‖1 - taup ε α ν β w p‖) * mobiusF (1 / 32) q / (q : ℝ) ≤ Cd := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => ?_).trans hT0
    exact div_nonneg (mul_nonneg (Finset.prod_nonneg fun p _ => norm_nonneg _)
      (mobiusF_pos (by norm_num) q).le) (Nat.cast_nonneg q)
  have hS1 : ∑ q ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
      (∏ p ∈ q.primeFactors, ‖1 - taup ε α ν β w p‖) * mobiusF (1 / 32) q
        * (q : ℝ) ^ ((1 / 32 : ℝ) - 1) ≤ 1 + Cd * ρ * (y / n) ^ (1 / 32 : ℝ) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => ?_).trans ?_
    · exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun p _ => norm_nonneg _)
        (mobiusF_pos (by norm_num) q).le) (Real.rpow_nonneg (Nat.cast_nonneg q) _)
    · rw [AQ.sum_sqfree_Icc_one _ hN1]
      simp only [Nat.primeFactors_one, Finset.prod_empty, mobiusF_one, Nat.cast_one,
        Real.one_rpow, mul_one]
      linarith

  have hterm : ∀ q₁ ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
      ‖(∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p)) / (q₁ : ℂ)
            * ((LLsum Ppoly y ((n : ℝ) * q₁) (n * q₁) 0 : ℝ) : ℂ)
          - (∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p)) / (q₁ : ℂ)
            * ((((n * q₁ : ℕ) : ℝ) / φ (n * q₁)
              * dPpoly (Real.log (y / ((n : ℝ) * q₁)) / Real.log y) / Real.log y : ℝ) : ℂ)‖
        ≤ 4 * |A| * mobiusF (1 / 32) n
          * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y
              * ((∏ p ∈ q₁.primeFactors, ‖1 - taup ε α ν β w p‖) * mobiusF (1 / 32) q₁
                  * (q₁ : ℝ) ^ ((1 / 32 : ℝ) - 1))
            + 1 / Real.log y ^ 2
              * ((∏ p ∈ q₁.primeFactors, ‖1 - taup ε α ν β w p‖) * mobiusF (1 / 32) q₁
                  / (q₁ : ℝ))) := by
    intro q₁ hq₁
    rw [Finset.mem_filter, Finset.mem_Icc] at hq₁
    obtain ⟨⟨hq1, hqN⟩, -, hcop⟩ := hq₁
    have hq1' : (1 : ℝ) ≤ q₁ := by exact_mod_cast hq1
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hkk1 : (1 : ℝ) ≤ (n : ℝ) * q₁ := by nlinarith
    have hkky : (n : ℝ) * q₁ ≤ y := by
      have h1 : (q₁ : ℝ) ≤ y / n := (Nat.cast_le.mpr hqN).trans (Nat.floor_le hz0.le)
      rw [le_div_iff₀ hn0] at h1
      linarith
    have hLL := (hA Ppoly 4 contDiff_Ppoly Ppoly_zero Distinct67.WPCSrc.AQ.Ppoly_C2_bound y hy2 ((n : ℝ) * q₁)
      hkk1 hkky (n * q₁) (Nat.mul_pos hn hq1)).1
    rw [deriv_Ppoly] at hLL
    exact AQ.term_le _ _ (norm_prod _ _) hy0 hly hn hq1 hcop hLL
  have hE1 := AQ.err1_sum_le hterm hS1 hS0 hrz hρl (mul_nonneg (by positivity) hFn0.le) hCd0 hrl hly2
  rw [Finset.sum_sub_distrib] at hE1

  have hP := hCp (Real.log y) ρ hly1 hρ hρly ε α ν β w hε hα hν hβ hw n hn (Real.log (y / n))
    ⟨hV0, hVly⟩ (fun v : ℝ => ((dPpoly ((Real.log (y / n) - v) / Real.log y) : ℝ) : ℂ))
    (AQ.contDiff_dPolyF _ _) (3 / 2) (1 / Real.log y)
    (by
      intro v hv
      have hx0 : 0 ≤ (Real.log (y / n) - v) / Real.log y := div_nonneg (by linarith [hv.2]) hly.le
      have hx1 : (Real.log (y / n) - v) / Real.log y ≤ 1 := by
        rw [div_le_one hly]
        linarith [hv.1]
      obtain ⟨h0, h1⟩ := dPpoly_mem hx0 hx1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
      exact h1)
    (by
      intro v hv
      have hx0 : 0 ≤ (Real.log (y / n) - v) / Real.log y := div_nonneg (by linarith [hv.2]) hly.le
      have hx1 : (Real.log (y / n) - v) / Real.log y ≤ 1 := by
        rw [div_le_one hly]
        linarith [hv.1]
      rw [(Distinct67.WPCSrc.AQ.hasDerivAt_dPolyF' _ _ v).deriv, Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_of_pos hly, div_le_div_iff_of_pos_right hly]
      rw [abs_neg]
      exact Distinct67.WPCSrc.abs_ddPpoly_le hx0 hx1)
  rw [Real.exp_log hz0] at hP
  simp only [sub_zero] at hP
  have hVl : Real.log (y / n) * (1 / Real.log y) ≤ 1 := by
    rw [mul_one_div, div_le_one hly]
    exact hVly
  have hE2 := AQ.err2_le hc0 hl0 (mul_nonneg (mul_nonneg hCp0 hρ.le) (by linarith)) hVl hP
  have hE1' := hE1.trans_eq (show 4 * |A| * mobiusF (1 / 32) n * (1 + 2 * Cd)
      * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2)
      = 4 * |A| * (1 + 2 * Cd) * (mobiusF (1 / 32) n
        * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2)) by ring)
  have hE2' := hE2.trans_eq (show 5 / 2 * (Cp * ρ * (1 + varpi n)) * ((n : ℝ) / φ n * (1 / Real.log y))
      = 5 / 2 * Cp * ((n : ℝ) / φ n * (1 + varpi n) * ρ / Real.log y) by ring)
  exact AQ.final_le (Qm := QQm (Real.log y) ε α ν β w (Real.log (y / n)))
    (QQn_eq_sum_LL hy1 ε α ν β w hn) (QQn_main_eq hy1 ε α ν β w hn) rfl
    hE1' hE2' (by positivity) (by positivity) (mul_nonneg hFn0.le (add_nonneg hrl hly2))
    (div_nonneg (mul_nonneg (mul_nonneg hc0 (by linarith)) hρ.le) hly.le)

end Distinct67.WPCSrc
end
end Src_Distinct67_WPC_SrcAQ

section Src_Distinct67_WPC_SrcLead

open MeasureTheory Complex
open scoped BigOperators Nat Real

noncomputable section

namespace Distinct67.WPCSrc

open BHB BHB.MT BHB.MTP

def JPprim (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, dPpoly t ^ 2

theorem hasDerivAt_JPprim (x : ℝ) : HasDerivAt JPprim (dPpoly x ^ 2) x :=
  ((continuous_dPpoly.pow 2).integral_hasStrictDerivAt 0 x).hasDerivAt

theorem JPprim_zero : JPprim 0 = 0 := intervalIntegral.integral_same

theorem JPprim_one : JPprim 1 = Jc := rfl

theorem continuous_PPpoly : Continuous PPpoly :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_PPpoly x).continuousAt

theorem PPpoly_one' : PPpoly 1 = Ic := by
  unfold Ic
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_PPpoly x)
    (continuous_Ppoly.intervalIntegrable 0 1), PPpoly_zero, sub_zero]

theorem SPpoly_one' : BHB.MTP.LR2.SPpoly 1 = I2c := by
  unfold I2c
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => BHB.MTP.LR2.hasDerivAt_SPpoly x)
    ((continuous_Ppoly.pow 2).intervalIntegrable 0 1), BHB.MTP.LR2.SPpoly_zero, sub_zero]

theorem L0c_eq' {ly : ℝ} (hly : 0 < ly) (lam : ℂ) :
    L0c ly lam = (Jc : ℂ) / ly + lam * ((P1c ^ 2 / 2 : ℝ) : ℂ) := by
  have hly0 : ly ≠ 0 := hly.ne'
  have e : L0c ly lam = ∫ V in (0 : ℝ)..ly,
      (((dPpoly (V / ly) ^ 2 / ly ^ 2 : ℝ) : ℂ)
        + lam * ((Ppoly (V / ly) * dPpoly (V / ly) / ly : ℝ) : ℂ)) := by
    unfold L0c
    refine intervalIntegral.integral_congr fun V _ => ?_
    simp only [AAm]
    push_cast
    ring
  have h₁ : ∀ V : ℝ, HasDerivAt (fun V => JPprim (V / ly) / ly) (dPpoly (V / ly) ^ 2 / ly ^ 2) V := by
    intro V
    refine ((BHB.MTP.LR2.hasDerivAt_comp_div ly V (hasDerivAt_JPprim (V / ly))).div_const
      ly).congr_deriv ?_
    field_simp
  have h₂ : ∀ V : ℝ, HasDerivAt (fun V => Ppoly (V / ly) ^ 2 / 2)
      (Ppoly (V / ly) * dPpoly (V / ly) / ly) V := by
    intro V
    refine (((BHB.MTP.LR2.hasDerivAt_comp_div ly V (hasDerivAt_Ppoly (V / ly))).pow 2).div_const
      2).congr_deriv ?_
    norm_num
    ring
  have hc := continuous_dPpoly
  have hp := continuous_Ppoly
  rw [e, BHB.MTP.LR2.integral_ofReal_add_mul lam h₁ h₂ (by fun_prop) (by fun_prop)]
  rw [div_self hly0, zero_div, JPprim_one, JPprim_zero, Ppoly_zero]
  unfold P1c
  push_cast
  ring

theorem Lfun_one' {ly : ℝ} (hly : 0 < ly) (lam : ℂ) :
    Lfun ly lam (fun _ => 1) = ((P1c ^ 2 / 2 : ℝ) : ℂ) + lam * ly * (I2c : ℂ) := by
  have hly0 : ly ≠ 0 := hly.ne'
  have hlyc : (ly : ℂ) ≠ 0 := by exact_mod_cast hly0
  have e : Lfun ly lam (fun _ => 1) = ∫ V in (0 : ℝ)..ly,
      (((dPpoly (V / ly) * Ppoly (V / ly) / ly : ℝ) : ℂ)
        + lam * ((Ppoly (V / ly) ^ 2 : ℝ) : ℂ)) := by
    unfold Lfun
    refine intervalIntegral.integral_congr fun V _ => ?_
    simp only
    rw [BHB.MTP.LR2.inner_one hly0 V]
    simp only [AAm]
    push_cast
    field_simp
  have h₁ : ∀ V : ℝ, HasDerivAt (fun V => Ppoly (V / ly) ^ 2 / 2)
      (dPpoly (V / ly) * Ppoly (V / ly) / ly) V := by
    intro V
    refine (((BHB.MTP.LR2.hasDerivAt_comp_div ly V (hasDerivAt_Ppoly (V / ly))).pow 2).div_const
      2).congr_deriv ?_
    norm_num
    ring
  have h₂ : ∀ V : ℝ, HasDerivAt (fun V => ly * BHB.MTP.LR2.SPpoly (V / ly)) (Ppoly (V / ly) ^ 2) V := by
    intro V
    refine ((BHB.MTP.LR2.hasDerivAt_comp_div ly V (BHB.MTP.LR2.hasDerivAt_SPpoly (V / ly))).const_mul
      ly).congr_deriv ?_
    field_simp
  have hc := continuous_dPpoly
  have hp := continuous_Ppoly
  rw [e, BHB.MTP.LR2.integral_ofReal_add_mul lam h₁ h₂ (by fun_prop) (by fun_prop)]
  rw [div_self hly0, zero_div, Ppoly_zero, SPpoly_one', BHB.MTP.LR2.SPpoly_zero]
  unfold P1c
  push_cast
  ring

theorem Lfun_id' {ly : ℝ} (hly : 0 < ly) (lam : ℂ) :
    Lfun ly lam (fun v => (v : ℂ))
      = ly * ((P1c * Ic - I2c : ℝ) : ℂ) + lam * ly ^ 2 * ((Ic ^ 2 / 2 : ℝ) : ℂ) := by
  have hly0 : ly ≠ 0 := hly.ne'
  have hlyc : (ly : ℂ) ≠ 0 := by exact_mod_cast hly0
  have e : Lfun ly lam (fun v => (v : ℂ)) = ∫ V in (0 : ℝ)..ly,
      (((dPpoly (V / ly) * PPpoly (V / ly) : ℝ) : ℂ)
        + lam * ((ly * Ppoly (V / ly) * PPpoly (V / ly) : ℝ) : ℂ)) := by
    unfold Lfun
    refine intervalIntegral.integral_congr fun V _ => ?_
    simp only
    rw [BHB.MTP.LR2.inner_id hly0 V]
    simp only [AAm]
    push_cast
    field_simp
  have h₁ : ∀ V : ℝ, HasDerivAt
      (fun V => ly * (Ppoly (V / ly) * PPpoly (V / ly) - BHB.MTP.LR2.SPpoly (V / ly)))
      (dPpoly (V / ly) * PPpoly (V / ly)) V := by
    intro V
    refine ((((BHB.MTP.LR2.hasDerivAt_comp_div ly V (hasDerivAt_Ppoly (V / ly))).mul
      (BHB.MTP.LR2.hasDerivAt_comp_div ly V (hasDerivAt_PPpoly (V / ly)))).sub
      (BHB.MTP.LR2.hasDerivAt_comp_div ly V (BHB.MTP.LR2.hasDerivAt_SPpoly (V / ly)))).const_mul
        ly).congr_deriv ?_
    field_simp
    ring
  have h₂ : ∀ V : ℝ, HasDerivAt (fun V => ly ^ 2 * PPpoly (V / ly) ^ 2 / 2)
      (ly * Ppoly (V / ly) * PPpoly (V / ly)) V := by
    intro V
    refine ((((BHB.MTP.LR2.hasDerivAt_comp_div ly V (hasDerivAt_PPpoly (V / ly))).pow 2).const_mul
      (ly ^ 2)).div_const 2).congr_deriv ?_
    norm_num
    field_simp
  have hc := continuous_dPpoly
  have hp := continuous_Ppoly
  have hpp := continuous_PPpoly
  rw [e, BHB.MTP.LR2.integral_ofReal_add_mul lam h₁ h₂ (by fun_prop) (by fun_prop)]
  rw [div_self hly0, zero_div, Ppoly_zero, PPpoly_one', PPpoly_zero, SPpoly_one',
    BHB.MTP.LR2.SPpoly_zero]
  unfold P1c
  push_cast
  ring

theorem G1_nu_zero' {ly : ℝ} (hly : 0 < ly) (ε α w : ℂ) :
    G1 ly ε α 0 w
      = ((Jc : ℂ) / ly + (ε + w) * ((P1c ^ 2 / 2 : ℝ) : ℂ) + (α - w) * (((P1c ^ 2 / 2 : ℝ) : ℂ) + (ε + w) * ly * (I2c : ℂ)))
          / (ε * (ε + α) * ε) := by
  have hY : Yker α 0 w = fun _ => (α - w) * 1 :=
    funext fun v => by rw [Yker_nu_zero]; ring
  unfold G1
  rw [hY, LR2.Lfun_smul, Lfun_one' hly, L0c_eq' hly, add_zero]

theorem G1_w_zero' {ly : ℝ} (hly : 0 < ly) (ε α ν : ℂ) :
    G1 ly ε α ν 0
      = ((Jc : ℂ) / ly + ε * ((P1c ^ 2 / 2 : ℝ) : ℂ) + (α - ν) * PhiN ly ε ν) / (ε * (ε + α) * (ε + ν)) := by
  have hY : Lfun ly (ε + 0) (Yker α ν 0) = (α - ν) * PhiN ly ε ν := by
    rw [LR2.Lfun_congr' hly.le (ε + 0) (D₂ := fun v => (α - ν) * exp (-ν * v))
      (fun v hv => Yker_w_zero α ν hv.1), LR2.Lfun_smul, add_zero]
    rfl
  unfold G1
  rw [hY, L0c_eq' hly, add_zero]

theorem PhiN_zero' {ly : ℝ} (hly : 0 < ly) (ε : ℂ) :
    PhiN ly ε 0 = ((P1c ^ 2 / 2 : ℝ) : ℂ) + ε * ly * (I2c : ℂ) := by
  have e : PhiN ly ε 0 = Lfun ly ε (fun _ => 1) := by
    unfold PhiN
    congr 1
    funext v
    simp
  rw [e, Lfun_one' hly]

theorem deriv_PhiN_zero' {ly : ℝ} (hly : 0 < ly) (ε : ℂ) :
    deriv (PhiN ly ε) 0 = -(ly * ((P1c * Ic - I2c : ℝ) : ℂ) + ε * ly ^ 2 * ((Ic ^ 2 / 2 : ℝ) : ℂ)) := by
  rw [(LR2.hasDerivAt_PhiN ly ε 0).deriv]
  have e : (∫ V in (0 : ℝ)..ly, AAm ly ε V * (((1 / ly : ℝ) : ℂ) *
      ∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * (-(v : ℂ) * exp (-0 * v))))
      = Lfun ly ε (fun v => (-1) * (v : ℂ)) := by
    unfold Lfun
    have h : ∀ v : ℝ, -(v : ℂ) * exp (-0 * v) = (-1) * (v : ℂ) := by
      intro v
      simp
    simp only [h]
  rw [e, LR2.Lfun_smul, Lfun_id' hly]
  ring

theorem cc_G1_alpha_sq' {ly ρ : ℝ} (hly : 0 < ly) (hρ : 0 < ρ) {ε : ℂ} (hε : 3 * ρ ≤ ‖ε‖) :
    cc ρ 2 (fun α => G1 ly ε α 0 0)
      = (((Jc : ℂ) / ly + ε * ((P1c ^ 2 / 2 : ℝ) : ℂ)) / ε ^ 2 - (((P1c ^ 2 / 2 : ℝ) : ℂ) + ε * ly * (I2c : ℂ)) / ε) / ε ^ 3 := by
  have hε' : ρ < ‖ε‖ := by linarith
  have e : (fun α => G1 ly ε α 0 0) = fun α =>
      (((Jc : ℂ) / ly + ε * ((P1c ^ 2 / 2 : ℝ) : ℂ)) + α * (((P1c ^ 2 / 2 : ℝ) : ℂ) + ε * ly * (I2c : ℂ))) / (ε * (ε + α) * ε) := by
    funext α
    rw [G1_nu_zero' hly]
    simp only [add_zero, sub_zero]
  rw [e, cc_two_slice hρ hε']

theorem cc_G1_alpha_nu' {ly ρ : ℝ} (hly : 0 < ly) (hρ : 0 < ρ) {ε : ℂ} (hε : 3 * ρ ≤ ‖ε‖) :
    cc ρ 1 (fun α => cc ρ 1 (fun ν => G1 ly ε α ν 0))
      = (((Jc : ℂ) / ly + ε * ((P1c ^ 2 / 2 : ℝ) : ℂ)) / ε ^ 2
          - (ly * ((P1c * Ic - I2c : ℝ) : ℂ) + ε * ly ^ 2 * ((Ic ^ 2 / 2 : ℝ) : ℂ))) / ε ^ 3 := by
  have hε' : ρ < ‖ε‖ := by linarith
  have hε0 : ε ≠ 0 := LR2.ne_zero_of_lt_norm hρ.le hε'
  obtain ⟨b₀, hb₀⟩ : ∃ b : ℂ, b = (Jc : ℂ) / ly + ε * ((P1c ^ 2 / 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨Φ₀, hΦ₀⟩ : ∃ b : ℂ, b = PhiN ly ε 0 := ⟨_, rfl⟩
  obtain ⟨Φ₁, hΦ₁⟩ : ∃ b : ℂ, b = deriv (PhiN ly ε) 0 := ⟨_, rfl⟩
  have hd : HasDerivAt (PhiN ly ε) Φ₁ 0 := hΦ₁ ▸ (differentiable_PhiN ly ε 0).hasDerivAt
  have inner : ∀ α : ℂ, ‖α‖ = ρ → cc ρ 1 (fun ν => G1 ly ε α ν 0)
      = (ε ^ 3)⁻¹ * (((-b₀ - ε * Φ₀) + α * (ε * Φ₁ - Φ₀)) / (ε + α)) := by
    intro α hα
    have hεα : ε + α ≠ 0 := LR2.add_ne_zero_of_norm_le hε' hα.le
    have e : (fun ν => G1 ly ε α ν 0)
        = fun ν => (b₀ + (α - ν) * PhiN ly ε ν) / (ε * (ε + α) * (ε + ν)) :=
      funext fun ν => by rw [hb₀]; exact G1_w_zero' hly ε α ν
    have hu : HasDerivAt (fun ν => b₀ + (α - ν) * PhiN ly ε ν)
        (-1 * PhiN ly ε 0 + (α - 0) * Φ₁) 0 :=
      (((hasDerivAt_id' (0 : ℂ)).const_sub α).mul hd).const_add b₀
    have hden : HasDerivAt (fun ν => ε * (ε + α) * (ε + ν)) (ε * (ε + α) * 1) 0 :=
      ((hasDerivAt_id' (0 : ℂ)).const_add ε).const_mul (ε * (ε + α))
    have hden0 : ε * (ε + α) * (ε + 0) ≠ 0 := by
      rw [add_zero]
      exact mul_ne_zero (mul_ne_zero hε0 hεα) hε0
    have hq : HasDerivAt (fun ν => (b₀ + (α - ν) * PhiN ly ε ν) / (ε * (ε + α) * (ε + ν)))
        (((-1 * PhiN ly ε 0 + (α - 0) * Φ₁) * (ε * (ε + α) * (ε + 0))
          - (b₀ + (α - 0) * PhiN ly ε 0) * (ε * (ε + α) * 1)) / (ε * (ε + α) * (ε + 0)) ^ 2) 0 :=
      hu.div hden hden0
    have hdiff : DifferentiableOn ℂ
        (fun ν => (b₀ + (α - ν) * PhiN ly ε ν) / (ε * (ε + α) * (ε + ν)))
        (Metric.closedBall 0 ρ) := by
      intro ν hν
      have hν' : ‖ν‖ ≤ ρ := by simpa using hν
      have h1 : ε + ν ≠ 0 := LR2.add_ne_zero_of_norm_le hε' hν'
      apply DifferentiableAt.differentiableWithinAt
      apply DifferentiableAt.div
      · exact (differentiableAt_const _).add
          (((differentiableAt_const _).sub differentiableAt_id).mul (differentiable_PhiN ly ε ν))
      · fun_prop
      · exact mul_ne_zero (mul_ne_zero hε0 hεα) h1
    rw [e, cc_one_eq_deriv hρ hdiff, hq.deriv, ← hΦ₀]
    simp only [sub_zero, add_zero, mul_one]
    field_simp
    ring
  have hΦ₀v : Φ₀ = ((P1c ^ 2 / 2 : ℝ) : ℂ) + ε * ly * (I2c : ℂ) := by rw [hΦ₀, PhiN_zero' hly]
  have hΦ₁v : Φ₁ = -(ly * ((P1c * Ic - I2c : ℝ) : ℂ) + ε * ly ^ 2 * ((Ic ^ 2 / 2 : ℝ) : ℂ)) := by
    rw [hΦ₁, deriv_PhiN_zero' hly]
  rw [cc_congr hρ.le 1 inner, LR2.cc_one_affine hρ hε', hΦ₁v, hb₀]
  field_simp
  ring

theorem cc_G1_alpha_w' {ly ρ : ℝ} (hly : 0 < ly) (hρ : 0 < ρ) {ε : ℂ} (hε : 3 * ρ ≤ ‖ε‖) :
    cc ρ 1 (fun α => cc ρ 1 (fun w => G1 ly ε α 0 w)) = 2 * ly * (I2c : ℂ) / ε ^ 3 := by
  have hε' : ρ < ‖ε‖ := by linarith
  have hε0 : ε ≠ 0 := LR2.ne_zero_of_lt_norm hρ.le hε'
  have inner : ∀ α : ℂ, ‖α‖ = ρ → cc ρ 1 (fun w => G1 ly ε α 0 w)
      = (ly * (I2c : ℂ) / ε ^ 2) * ((-ε + α * 1) / (ε + α)) := by
    intro α hα
    have hεα : ε + α ≠ 0 := LR2.add_ne_zero_of_norm_le hε' hα.le
    have e : (fun w => G1 ly ε α 0 w) = fun w =>
        ((Jc : ℂ) / ly + ε * ((P1c ^ 2 / 2 : ℝ) : ℂ) + α * (((P1c ^ 2 / 2 : ℝ) : ℂ) + ε * ly * (I2c : ℂ))) / (ε * (ε + α) * ε)
          + w * (ly * (I2c : ℂ) * (α - ε) / (ε * (ε + α) * ε)
            + w * (-(ly * (I2c : ℂ)) / (ε * (ε + α) * ε))) := by
      funext w
      rw [G1_nu_zero' hly]
      ring
    rw [e, LR2.cc_one_quad hρ]
    field_simp
    ring
  rw [cc_congr hρ.le 1 inner, LR2.cc_one_affine hρ hε']
  field_simp
  ring

theorem DDc_Glead {ly ρ : ℝ} (hly : 0 < ly) (hρ : 0 < ρ) {ε : ℂ} (hε : 3 * ρ ≤ ‖ε‖) :
    DDc ρ (fun α ν β w => Zl ε α ν β * SSlead ly ε α ν β w) = Xi ly ε := by
  have h0 : ‖(0 : ℂ)‖ ≤ ρ := by simpa using hρ.le
  have hε0 : ε ≠ 0 := by
    intro h
    rw [h, norm_zero] at hε
    linarith
  have e1 : cc ρ 2 (fun α => cc ρ 1 (fun β => Zl ε α 0 β * SSlead ly ε α 0 β 0))
      = cc ρ 2 (fun α => -1 * G1 ly ε α 0 0) :=
    cc_congr hρ.le 2 fun α hα => by
      rw [cc_beta_Glead hly hρ hε hα.le h0 h0]
      ring
  have e2 : cc ρ 1 (fun α => cc ρ 1 (fun ν => cc ρ 1 (fun β => Zl ε α ν β * SSlead ly ε α ν β 0)))
      = cc ρ 1 (fun α => -1 * cc ρ 1 (fun ν => G1 ly ε α ν 0)) :=
    cc_congr hρ.le 1 fun α hα => by
      rw [← cc_const_mul]
      exact cc_congr hρ.le 1 fun ν hν => by
        rw [cc_beta_Glead hly hρ hε hα.le hν.le h0]
        ring
  have e3 : cc ρ 1 (fun α => cc ρ 1 (fun w => cc ρ 1 (fun β => Zl ε α 0 β * SSlead ly ε α 0 β w)))
      = cc ρ 1 (fun α => -1 * cc ρ 1 (fun w => G1 ly ε α 0 w)) :=
    cc_congr hρ.le 1 fun α hα => by
      rw [← cc_const_mul]
      exact cc_congr hρ.le 1 fun w hw => by
        rw [cc_beta_Glead hly hρ hε hα.le h0 hw.le]
        ring
  unfold DDc
  rw [e1, e2, e3, cc_const_mul, cc_const_mul, cc_const_mul, cc_G1_alpha_sq' hly hρ hε,
    cc_G1_alpha_nu' hly hρ hε, cc_G1_alpha_w' hly hρ hε]
  rw [Xi_eq']
  unfold Xi'
  have hly0 : (ly : ℂ) ≠ 0 := by exact_mod_cast hly.ne'
  push_cast
  field_simp
  ring

theorem sqInt_exp_Xi {r : ℝ} (hr : 0 < r) {ly : ℝ} (hly : ly ≠ 0) (L₀ : ℝ) :
    (2 * π * I)⁻¹ * sqInt r (fun ε => exp (ε * (L₀ : ℂ)) * Xi ly ε) = (leadPoly L₀ ly : ℂ) := by
  have hc := fun n : ℕ => BHB.MTP.SQ.continuousOn_exp_div_pow_sqBdy hr (L₀ : ℂ) n
  set a4 : ℂ := ((3 * Jc : ℝ) : ℂ) with ha4
  set a3 : ℂ := ((P1c ^ 2 / 2 : ℝ) : ℂ) with ha3
  set a2 : ℂ := ((P1c * Ic - I2c : ℝ) : ℂ) with ha2
  set a1 : ℂ := ((Ic ^ 2 / 2 : ℝ) : ℂ) with ha1
  have e : (fun ε : ℂ => exp (ε * (L₀ : ℂ)) * Xi ly ε)
      = fun ε : ℂ => a4 / ly * (exp ((L₀ : ℂ) * ε) / ε ^ (4 + 1))
        + a3 * (exp ((L₀ : ℂ) * ε) / ε ^ (3 + 1))
        - a2 * ly * (exp ((L₀ : ℂ) * ε) / ε ^ (2 + 1))
        - a1 * ly ^ 2 * (exp ((L₀ : ℂ) * ε) / ε ^ (1 + 1)) := by
    funext ε
    rw [Xi_eq']
    unfold Xi'
    rw [mul_comm ε (L₀ : ℂ), ha4, ha3, ha2, ha1]
    push_cast
    ring
  have h1 : ContinuousOn (fun ε : ℂ => a4 / ly * (exp ((L₀ : ℂ) * ε) / ε ^ (4 + 1)))
      (sqBdy r) := continuousOn_const.mul (hc (4 + 1))
  have h2 : ContinuousOn (fun ε : ℂ => a3 * (exp ((L₀ : ℂ) * ε) / ε ^ (3 + 1)))
      (sqBdy r) := continuousOn_const.mul (hc (3 + 1))
  have h3 : ContinuousOn (fun ε : ℂ => a2 * ly * (exp ((L₀ : ℂ) * ε) / ε ^ (2 + 1)))
      (sqBdy r) := continuousOn_const.mul (hc (2 + 1))
  have h4 : ContinuousOn (fun ε : ℂ => a1 * ly ^ 2 * (exp ((L₀ : ℂ) * ε) / ε ^ (1 + 1)))
      (sqBdy r) := continuousOn_const.mul (hc (1 + 1))
  have h12 : ContinuousOn (fun ε : ℂ => a4 / ly * (exp ((L₀ : ℂ) * ε) / ε ^ (4 + 1))
      + a3 * (exp ((L₀ : ℂ) * ε) / ε ^ (3 + 1))) (sqBdy r) := h1.add h2
  have h123 : ContinuousOn (fun ε : ℂ => a4 / ly * (exp ((L₀ : ℂ) * ε) / ε ^ (4 + 1))
      + a3 * (exp ((L₀ : ℂ) * ε) / ε ^ (3 + 1))
      - a2 * ly * (exp ((L₀ : ℂ) * ε) / ε ^ (2 + 1))) (sqBdy r) := h12.sub h3
  rw [e, sqInt_sub hr.le h123 h4, sqInt_sub hr.le h12 h3,
    sqInt_add hr.le h1 h2, sqInt_const_mul, sqInt_const_mul, sqInt_const_mul, sqInt_const_mul,
    sqInt_exp_div_pow hr, sqInt_exp_div_pow hr, sqInt_exp_div_pow hr, sqInt_exp_div_pow hr]
  have hπ : (2 * π * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hly' : (ly : ℂ) ≠ 0 := by exact_mod_cast hly
  rw [leadPoly_eq']
  unfold leadPoly'
  rw [ha4, ha3, ha2, ha1]
  simp only [Nat.factorial]
  push_cast
  field_simp
  ring

theorem leadPoly_diag {θ L : ℝ} (hθ : θ ≠ 0) (hL : L ≠ 0) :
    leadPoly L (θ * L) = -(cP θ) / 2 * L ^ 3 := by
  rw [leadPoly_eq', cP_eq']
  unfold leadPoly' cP'
  field_simp
  ring

theorem leadPoly_approx {θ : ℝ} (hθ : 0 < θ) (c : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 1 ≤ L →
    |leadPoly (L - c) (θ * L) - -(cP θ) / 2 * L ^ 3| ≤ K * L ^ 2 := by
  set a2 : ℝ := -(c * Jc / (2 * θ)) - c * P1c ^ 2 / 4 + θ * (P1c * Ic - I2c) * c + θ ^ 2 * Ic ^ 2 * c / 2
    with ha2
  set a1 : ℝ := 3 * c ^ 2 * Jc / (4 * θ) + c ^ 2 * P1c ^ 2 / 4 - θ * (P1c * Ic - I2c) * c ^ 2 / 2 with ha1
  set a0 : ℝ := -(c ^ 3 * Jc / (2 * θ)) - c ^ 3 * P1c ^ 2 / 12 with ha0
  set am : ℝ := c ^ 4 * Jc / (8 * θ) with ham
  refine ⟨|a2| + |a1| + |a0| + |am|, by positivity, fun L hL => ?_⟩
  have hL0 : 0 < L := by linarith
  have e : leadPoly (L - c) (θ * L) - -(cP θ) / 2 * L ^ 3 = a2 * L ^ 2 + a1 * L + a0 + am / L := by
    rw [← leadPoly_diag hθ.ne' hL0.ne']
    rw [leadPoly_eq']
    unfold leadPoly'
    rw [ha2, ha1, ha0, ham]
    field_simp
    ring
  rw [e]
  have hL2 : L ≤ L ^ 2 := by nlinarith
  have h1L2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith
  have hinv : 1 / L ≤ L ^ 2 := by
    rw [div_le_iff₀ hL0]
    nlinarith
  have b2 : |a2 * L ^ 2| = |a2| * L ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ L ^ 2)]
  have b1 : |a1 * L| ≤ |a1| * L ^ 2 := by
    rw [abs_mul, abs_of_pos hL0]
    exact mul_le_mul_of_nonneg_left hL2 (abs_nonneg _)
  have b0 : |a0| ≤ |a0| * L ^ 2 := by
    have := mul_le_mul_of_nonneg_left h1L2 (abs_nonneg a0)
    linarith
  have bm : |am / L| ≤ |am| * L ^ 2 := by
    rw [abs_div, abs_of_pos hL0, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
  calc |a2 * L ^ 2 + a1 * L + a0 + am / L|
      ≤ |a2 * L ^ 2| + |a1 * L| + |a0| + |am / L| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ |a2| * L ^ 2 + |a1| * L ^ 2 + |a0| * L ^ 2 + |am| * L ^ 2 := by
        rw [b2]
        linarith
    _ = (|a2| + |a1| + |a0| + |am|) * L ^ 2 := by ring

theorem cM_add_cP {θ : ℝ} (hθ : θ ≠ 0) : cM θ + cP θ = c2 θ := by
  rw [cM_eq', cP_eq', c2_eq']
  unfold cM' cP' c2'
  field_simp
  ring

end Distinct67.WPCSrc
end
end Src_Distinct67_WPC_SrcLead

section Src_Distinct67_WPC_SrcT2

open MeasureTheory
open scoped BigOperators Real

noncomputable section

namespace Distinct67.WPCSrc

open BHB BHB.MT BHB.M2

theorem Jc_nonneg : 0 ≤ Jc := by
  unfold Jc
  exact intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _

theorem I2c_nonneg : 0 ≤ I2c := by
  unfold I2c
  exact intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _

namespace DL

theorem integral_dP_sq' : ∫ u in (0 : ℝ)..1, -dPpoly (1 - u) * -dPpoly (1 - u) = Jc := by
  have e : ∀ u : ℝ, -dPpoly (1 - u) * -dPpoly (1 - u) = (fun x => dPpoly x ^ 2) (1 - u) := by
    intro u
    simp only
    ring
  simp only [e]
  rw [intervalIntegral.integral_comp_sub_left (fun x => dPpoly x ^ 2) 1]
  norm_num
  rfl

theorem integral_P_sq' : ∫ u in (0 : ℝ)..1, Ppoly (1 - u) * Ppoly (1 - u) = I2c := by
  have e : ∀ u : ℝ, Ppoly (1 - u) * Ppoly (1 - u) = (fun x => Ppoly x ^ 2) (1 - u) := by
    intro u
    simp only
    ring
  simp only [e]
  rw [intervalIntegral.integral_comp_sub_left (fun x => Ppoly x ^ 2) 1]
  norm_num
  rfl

theorem integral_dP_P' : ∫ u in (0 : ℝ)..1, -dPpoly (1 - u) * Ppoly (1 - u) = -(P1c ^ 2 / 2) := by
  have e : ∀ u : ℝ, -dPpoly (1 - u) * Ppoly (1 - u) = (fun x => -(dPpoly x * Ppoly x)) (1 - u) := by
    intro u
    simp only
    ring
  simp only [e]
  rw [intervalIntegral.integral_comp_sub_left (fun x => -(dPpoly x * Ppoly x)) 1]
  norm_num
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x => Ppoly x ^ 2 / 2) (dPpoly x * Ppoly x) x := by
    intro x _
    refine (((hasDerivAt_Ppoly x).pow 2).div_const 2).congr_deriv ?_
    push_cast
    ring
  have hc : Continuous (fun x => dPpoly x * Ppoly x) := continuous_dPpoly.mul continuous_Ppoly
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1), Ppoly_zero]
  unfold P1c
  ring

end DL

theorem sum_integral_dF (i j : ℕ) (hij : i + j ≤ 3) :
    ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * ∫ u in (0 : ℝ)..1, dF r₁ u * dF r₂ u * u ^ (i - r₂ + (j - r₁))
      = kap i j := by
  have hi : i ≤ 3 := by omega
  have hj : j ≤ 3 := by omega
  rw [BHB.M2.DL.sum_integral_eq, kap_eq']
  simp only [BHB.M2.sum_choose_dF i hi, BHB.M2.sum_choose_dF j hj]
  interval_cases i <;> interval_cases j <;> first
    | omega
    | (simp (config := {decide := true}) only [kap', ↓reduceIte, mul_zero, zero_mul,
        intervalIntegral.integral_zero]; done)
    | (simp (config := {decide := true}) only [kap', ↓reduceIte]; first
        | exact DL.integral_dP_sq'
        | exact DL.integral_dP_P'
        | exact DL.integral_P_sq'
        | (simp only [mul_comm (Ppoly _)]; exact DL.integral_dP_P'))

theorem BrSum_asymp' {C₀ : ℝ} (hM : MobiusHyp C₀) {θ : ℝ} (hθ : 0 < θ) : ∃ C T₀ : ℝ,
    ∀ T : ℝ, T₀ ≤ T → ∀ l : ℝ,
      |BrSum θ T l - (l ^ 3 * Jc / (3 * Real.log (ymol θ T)) + l ^ 2 * (P1c ^ 2 / 2)
          + l * Real.log (ymol θ T) * I2c)|
        ≤ C * (1 + |l| + Real.log (ymol θ T)) ^ 3 / Real.log (ymol θ T) ^ 2 := by
  obtain ⟨C, T₀, h⟩ := Dsum_asymp hM hθ
  refine ⟨(|(1 / 3 : ℝ)| + |stj 0| + |-(2 * stj 1)| + |2 * stj 2|) * |C|
      + (|(1 / 2 : ℝ)| + |stj 0| + |-(2 * stj 1)|) * |C|
      + (|(1 / 2 : ℝ)| + |stj 0| + |-(2 * stj 1)|) * |C|
      + (|(1 : ℝ)| + |2 * stj 0|) * |C|
      + 1 / 6 * |C| + 1 / 6 * |C| + 1 / 2 * |C| + 1 / 2 * |C|
      + (|stj 0| + |-(2 * stj 1)| + |2 * stj 2|) * |Jc|
      + (|stj 0| + |-(2 * stj 1)|) * P1c ^ 2
      + |2 * stj 0 * I2c| * 1, max T₀ (Real.exp (1 / θ)), fun T hT l => ?_⟩
  have hT0 : T₀ ≤ T := le_trans (le_max_left _ _) hT
  have hTe : Real.exp (1 / θ) ≤ T := le_trans (le_max_right _ _) hT
  have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe
  have hly1 : 1 ≤ Real.log (ymol θ T) := by
    rw [BHB.MT.log_ymol hTpos θ]
    have h1 : 1 / θ ≤ Real.log T := (Real.le_log_iff_exp_le hTpos).mpr hTe
    calc (1 : ℝ) = θ * (1 / θ) := by field_simp
      _ ≤ θ * Real.log T := mul_le_mul_of_nonneg_left h1 hθ.le
  have hD := h T hT0
  rw [BrSum_eq]
  generalize Real.log (ymol θ T) = ly at hly1 hD ⊢
  have hly0 : 0 < ly := by linarith
  have hlyne : ly ≠ 0 := hly0.ne'
  have hlS : |l| ≤ 1 + |l| + ly := by linarith
  have hlyS : ly ≤ 1 + |l| + ly := by
    have := abs_nonneg l
    linarith
  have hS1 : 1 ≤ 1 + |l| + ly := hly1.trans hlyS
  generalize 1 + |l| + ly = S at hlS hlyS hS1 ⊢
  have hCabs : ∀ i j : ℕ, i + j ≤ 3 →
      |Dsum θ T i j - kap i j * ly ^ (i + j) / ly| ≤ |C| * ly ^ (i + j) / ly ^ 2 := by
    intro i j hij
    refine (hD i j hij).trans ?_
    have h1 : 0 ≤ ly ^ (i + j) / ly ^ 2 := by positivity
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) h1
  have d00 := hCabs 0 0 (by norm_num)
  have d10 := hCabs 1 0 (by norm_num)
  have d01 := hCabs 0 1 (by norm_num)
  have d11 := hCabs 1 1 (by norm_num)
  have d30 := hCabs 3 0 (by norm_num)
  have d03 := hCabs 0 3 (by norm_num)
  have d21 := hCabs 2 1 (by norm_num)
  have d12 := hCabs 1 2 (by norm_num)
  have k00 : kap 0 0 = Jc := by rw [kap_eq']; simp [kap']
  have k10 : kap 1 0 = -(P1c ^ 2 / 2) := by rw [kap_eq']; simp [kap']
  have k01 : kap 0 1 = -(P1c ^ 2 / 2) := by rw [kap_eq']; simp [kap']
  have k11 : kap 1 1 = I2c := by rw [kap_eq']; simp [kap']
  rw [k00] at d00
  rw [k10] at d10
  rw [k01] at d01
  rw [k11] at d11
  rw [DL.kap_30] at d30
  rw [DL.kap_03] at d03
  rw [DL.kap_21] at d21
  rw [DL.kap_12] at d12
  have hC0 : 0 ≤ |C| := abs_nonneg C

  have a3 : |l ^ 3 / 3 + stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2|
      ≤ (|(1 / 3 : ℝ)| + |stj 0| + |-(2 * stj 1)| + |2 * stj 2|) * S ^ 3 := by
    have e : l ^ 3 / 3 + stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2
        = 1 / 3 * l ^ 3 + stj 0 * l ^ 2 + -(2 * stj 1) * l + 2 * stj 2 := by ring
    rw [e]
    exact DL.abs_cub_le hlS hS1 _ _ _ _
  have a2 : |l ^ 2 / 2 + stj 0 * l - 2 * stj 1|
      ≤ (|(1 / 2 : ℝ)| + |stj 0| + |-(2 * stj 1)|) * S ^ 2 := by
    have e : l ^ 2 / 2 + stj 0 * l - 2 * stj 1 = 1 / 2 * l ^ 2 + stj 0 * l + -(2 * stj 1) := by
      ring
    rw [e]
    exact DL.abs_quad_le hlS hS1 _ _ _
  have a1 : |l + 2 * stj 0| ≤ (|(1 : ℝ)| + |2 * stj 0|) * S ^ 1 := by
    have e : l + 2 * stj 0 = 1 * l + 2 * stj 0 := by ring
    rw [e]
    exact DL.abs_lin_le hlS hS1 _ _
  have r2 : |stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2|
      ≤ (|stj 0| + |-(2 * stj 1)| + |2 * stj 2|) * S ^ 2 := by
    have e : stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2
        = stj 0 * l ^ 2 + -(2 * stj 1) * l + 2 * stj 2 := by ring
    rw [e]
    exact DL.abs_quad_le hlS hS1 _ _ _
  have r1 : |stj 0 * l - 2 * stj 1| ≤ (|stj 0| + |-(2 * stj 1)|) * S ^ 1 := by
    have e : stj 0 * l - 2 * stj 1 = stj 0 * l + -(2 * stj 1) := by ring
    rw [e]
    exact DL.abs_lin_le hlS hS1 _ _
  have r0 : |2 * stj 0 * I2c| ≤ |2 * stj 0 * I2c| * S ^ 0 := by
    rw [pow_zero, mul_one]
  have c6 : |(1 / 6 : ℝ)| ≤ 1 / 6 * S ^ 0 := by
    rw [pow_zero, mul_one, abs_of_nonneg (by norm_num)]
  have c2 : |(1 / 2 : ℝ)| ≤ 1 / 2 * S ^ 0 := by
    rw [pow_zero, mul_one, abs_of_nonneg (by norm_num)]
  have e1 : |Jc * ly ^ 1 / ly ^ 2| ≤ |Jc| * ly ^ 1 / ly ^ 2 := by
    rw [mul_div_assoc, mul_div_assoc, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ly ^ 1 / ly ^ 2)]
  have e2 : |P1c ^ 2 * ly ^ 2 / ly ^ 2| ≤ P1c ^ 2 * ly ^ 2 / ly ^ 2 :=
    le_of_eq (abs_of_nonneg (by positivity))
  have e3 : |1 * ly ^ 3 / ly ^ 2| ≤ 1 * ly ^ 3 / ly ^ 2 :=
    le_of_eq (abs_of_nonneg (by positivity))

  have b1 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) hC0 a3 d00
  have b2 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) hC0 a2 d10
  have b3 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) hC0 a2 d01
  have b4 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) hC0 a1 d11
  have b5 := DL.prod_bound hly1 hlyS (by norm_num) (by norm_num) hC0 c6 d30
  have b6 := DL.prod_bound hly1 hlyS (by norm_num) (by norm_num) hC0 c6 d03
  have b7 := DL.prod_bound hly1 hlyS (by norm_num) (by norm_num) hC0 c2 d21
  have b8 := DL.prod_bound hly1 hlyS (by norm_num) (by norm_num) hC0 c2 d12
  have b9 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) (abs_nonneg Jc) r2 e1
  have b10 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) (by positivity) r1 e2
  have b11 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) (by norm_num) r0 e3
  have hid : (l ^ 3 / 3 + stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2) * Dsum θ T 0 0
        - (l ^ 2 / 2 + stj 0 * l - 2 * stj 1) * (Dsum θ T 1 0 + Dsum θ T 0 1)
        + (l + 2 * stj 0) * Dsum θ T 1 1
        + (Dsum θ T 3 0 + Dsum θ T 0 3) / 6 - (Dsum θ T 2 1 + Dsum θ T 1 2) / 2
        - (l ^ 3 * Jc / (3 * ly) + l ^ 2 * (P1c ^ 2 / 2) + l * ly * I2c)
      = (l ^ 3 / 3 + stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2)
            * (Dsum θ T 0 0 - Jc * ly ^ (0 + 0) / ly)
        - (l ^ 2 / 2 + stj 0 * l - 2 * stj 1) * (Dsum θ T 1 0 - -(P1c ^ 2 / 2) * ly ^ (1 + 0) / ly)
        - (l ^ 2 / 2 + stj 0 * l - 2 * stj 1) * (Dsum θ T 0 1 - -(P1c ^ 2 / 2) * ly ^ (0 + 1) / ly)
        + (l + 2 * stj 0) * (Dsum θ T 1 1 - I2c * ly ^ (1 + 1) / ly)
        + 1 / 6 * (Dsum θ T 3 0 - 0 * ly ^ (3 + 0) / ly)
        + 1 / 6 * (Dsum θ T 0 3 - 0 * ly ^ (0 + 3) / ly)
        - 1 / 2 * (Dsum θ T 2 1 - 0 * ly ^ (2 + 1) / ly)
        - 1 / 2 * (Dsum θ T 1 2 - 0 * ly ^ (1 + 2) / ly)
        + (stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2) * (Jc * ly ^ 1 / ly ^ 2)
        + (stj 0 * l - 2 * stj 1) * (P1c ^ 2 * ly ^ 2 / ly ^ 2)
        + 2 * stj 0 * I2c * (1 * ly ^ 3 / ly ^ 2) := by
    field_simp
    ring
  rw [hid]
  refine (DL.abs_sum11_le b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11).trans (le_of_eq ?_)
  ring

theorem integral_main_le' (w : Weight) {θ : ℝ} (hθ : 0 < θ) (_hθ1 : θ ≤ 1) : ∃ C T₀ : ℝ,
    ∀ T : ℝ, T₀ ≤ T →
      |(∫ t : ℝ, H0 w T t * (Real.log (|t| / (2 * π)) ^ 3 * Jc / (3 * Real.log (ymol θ T))
            + Real.log (|t| / (2 * π)) ^ 2 * (P1c ^ 2 / 2)
            + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * I2c))
          - cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)|
        ≤ C * T * Real.log T ^ 2 := by
  obtain ⟨C, T₁, h⟩ := H0_moment w
  have hJ := Jc_nonneg
  have hI2 := I2c_nonneg
  refine ⟨|C| * (Jc / (3 * θ) + P1c ^ 2 / 2 + θ * I2c), max T₁ 3, fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_max_left _ _) hT
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT3
  have hL0 : 0 < Real.log T := lt_of_lt_of_le zero_lt_one hL
  have hly : Real.log (ymol θ T) = θ * Real.log T := BHB.MT.log_ymol hT0 θ
  rw [hly]
  set L := Real.log T with hLdef
  have m3 := h T hT1 3 (by norm_num)
  have m2 := h T hT1 2 (by norm_num)
  have m1 := h T hT1 1 (by norm_num)
  set M3 := ∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 3 with hM3
  set M2 := ∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 2 with hM2
  set M1 := ∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 1 with hM1
  have i3 := (integrable_H0_log w hT0 3).const_mul (Jc / (3 * (θ * L)))
  have i2 := (integrable_H0_log w hT0 2).const_mul (P1c ^ 2 / 2)
  have i1 := (integrable_H0_log w hT0 1).const_mul (θ * L * I2c)
  have e : (∫ t : ℝ, H0 w T t * (Real.log (|t| / (2 * π)) ^ 3 * Jc / (3 * (θ * L))
        + Real.log (|t| / (2 * π)) ^ 2 * (P1c ^ 2 / 2)
        + Real.log (|t| / (2 * π)) * (θ * L) * I2c))
      = Jc / (3 * (θ * L)) * M3 + P1c ^ 2 / 2 * M2 + θ * L * I2c * M1 := by
    have s : (∫ t : ℝ, H0 w T t * (Real.log (|t| / (2 * π)) ^ 3 * Jc / (3 * (θ * L))
          + Real.log (|t| / (2 * π)) ^ 2 * (P1c ^ 2 / 2)
          + Real.log (|t| / (2 * π)) * (θ * L) * I2c))
        = ∫ t : ℝ, (Jc / (3 * (θ * L)) * (H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
          + P1c ^ 2 / 2 * (H0 w T t * Real.log (|t| / (2 * π)) ^ 2))
          + θ * L * I2c * (H0 w T t * Real.log (|t| / (2 * π)) ^ 1) :=
      integral_congr_ae (Filter.Eventually.of_forall fun t => by ring)
    have i32 : Integrable (fun t : ℝ => Jc / (3 * (θ * L)) * (H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
        + P1c ^ 2 / 2 * (H0 w T t * Real.log (|t| / (2 * π)) ^ 2)) := i3.add i2
    rw [s, integral_add i32 i1, integral_add i3 i2, integral_const_mul, integral_const_mul,
      integral_const_mul]
  rw [e]
  have hθ0 : θ ≠ 0 := hθ.ne'
  have hLne : L ≠ 0 := hL0.ne'
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  have key : Jc / (3 * (θ * L)) * M3 + P1c ^ 2 / 2 * M2 + θ * L * I2c * M1
        - cM θ * w.kap1 * T * L ^ 3 / (2 * π)
      = Jc / (3 * (θ * L)) * (M3 - w.kap1 / (2 * π) * T * L ^ (3 + 1))
        + P1c ^ 2 / 2 * (M2 - w.kap1 / (2 * π) * T * L ^ (2 + 1))
        + θ * L * I2c * (M1 - w.kap1 / (2 * π) * T * L ^ (1 + 1)) := by
    rw [cM_eq']
    unfold cM'
    field_simp
    ring
  rw [key]
  have c3 : 0 ≤ Jc / (3 * (θ * L)) := div_nonneg hJ (by positivity)
  have c2 : 0 ≤ P1c ^ 2 / 2 := by positivity
  have c1 : 0 ≤ θ * L * I2c := mul_nonneg (by positivity) hI2
  have hTL : 0 ≤ T * L ^ 2 := by positivity
  have hC := le_abs_self C
  have b3 : |Jc / (3 * (θ * L)) * (M3 - w.kap1 / (2 * π) * T * L ^ (3 + 1))|
      ≤ |C| * (Jc / (3 * θ)) * (T * L ^ 2) := by
    rw [abs_mul, abs_of_nonneg c3]
    calc Jc / (3 * (θ * L)) * |M3 - w.kap1 / (2 * π) * T * L ^ (3 + 1)|
        ≤ Jc / (3 * (θ * L)) * (C * T * L ^ 3) := mul_le_mul_of_nonneg_left m3 c3
      _ = C * (Jc / (3 * θ) * (T * L ^ 2)) := by
          field_simp
      _ ≤ |C| * (Jc / (3 * θ) * (T * L ^ 2)) :=
          mul_le_mul_of_nonneg_right hC (mul_nonneg (div_nonneg hJ (by positivity)) hTL)
      _ = |C| * (Jc / (3 * θ)) * (T * L ^ 2) := by ring
  have b2 : |P1c ^ 2 / 2 * (M2 - w.kap1 / (2 * π) * T * L ^ (2 + 1))|
      ≤ |C| * (P1c ^ 2 / 2) * (T * L ^ 2) := by
    rw [abs_mul, abs_of_nonneg c2]
    calc P1c ^ 2 / 2 * |M2 - w.kap1 / (2 * π) * T * L ^ (2 + 1)|
        ≤ P1c ^ 2 / 2 * (C * T * L ^ 2) := mul_le_mul_of_nonneg_left m2 c2
      _ = C * (P1c ^ 2 / 2 * (T * L ^ 2)) := by ring
      _ ≤ |C| * (P1c ^ 2 / 2 * (T * L ^ 2)) :=
          mul_le_mul_of_nonneg_right hC (mul_nonneg c2 hTL)
      _ = |C| * (P1c ^ 2 / 2) * (T * L ^ 2) := by ring
  have b1 : |θ * L * I2c * (M1 - w.kap1 / (2 * π) * T * L ^ (1 + 1))|
      ≤ |C| * (θ * I2c) * (T * L ^ 2) := by
    rw [abs_mul, abs_of_nonneg c1]
    calc θ * L * I2c * |M1 - w.kap1 / (2 * π) * T * L ^ (1 + 1)|
        ≤ θ * L * I2c * (C * T * L ^ 1) := mul_le_mul_of_nonneg_left m1 c1
      _ = C * (θ * I2c * (T * L ^ 2)) := by ring
      _ ≤ |C| * (θ * I2c * (T * L ^ 2)) :=
          mul_le_mul_of_nonneg_right hC (mul_nonneg (mul_nonneg hθ.le hI2) hTL)
      _ = |C| * (θ * I2c) * (T * L ^ 2) := by ring
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  calc _ ≤ |C| * (Jc / (3 * θ)) * (T * L ^ 2) + |C| * (P1c ^ 2 / 2) * (T * L ^ 2)
          + |C| * (θ * I2c) * (T * L ^ 2) := add_le_add (add_le_add b3 b2) b1
    _ = |C| * (Jc / (3 * θ) + P1c ^ 2 / 2 + θ * I2c) * T * L ^ 2 := by ring

theorem M2pred_asymp (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {C₀ : ℝ}
    (hM : MobiusHyp C₀) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |M2pred w θ T - cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)| ≤ C * T * Real.log T ^ 2 := by
  obtain ⟨C₁, T₁, h₁⟩ := BrSum_asymp' hM hθ
  obtain ⟨C₂, T₂, h₂⟩ := integral_main_le' w hθ hθ1
  obtain ⟨C₃, T₃, h₃⟩ := integral_err_le w hθ hθ1
  refine ⟨|C₁| * |C₃| + |C₂|, max (max T₁ T₂) (max T₃ 3), fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : T₃ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT4 : (3 : ℝ) ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hT0 : 0 < T := by linarith
  have hL0 : 0 ≤ Real.log T := le_trans zero_le_one (one_le_log hT4)
  have hly0 : 0 ≤ Real.log (ymol θ T) :=
    Real.log_nonneg (Real.one_le_rpow (by linarith) hθ.le)
  have hTL : 0 ≤ T * Real.log T ^ 2 := by positivity
  have a2 := h₂ T hT2
  obtain ⟨i3, a3⟩ := h₃ T hT3
  have hI := integrable_H0_BrSum w θ hT0
  have hm : Integrable (fun t : ℝ => H0 w T t
      * (Real.log (|t| / (2 * π)) ^ 3 * Jc / (3 * Real.log (ymol θ T))
        + Real.log (|t| / (2 * π)) ^ 2 * (P1c ^ 2 / 2)
        + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * I2c)) := by
    have j1 := (integrable_H0_log w hT0 3).const_mul (Jc / (3 * Real.log (ymol θ T)))
    have j2 := (integrable_H0_log w hT0 2).const_mul (P1c ^ 2 / 2)
    have j3 := (integrable_H0_log w hT0 1).const_mul (Real.log (ymol θ T) * I2c)
    refine ((j1.add j2).add j3).congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply]
    ring
  rw [M2pred_eq_integral w θ hT0]
  have e : (∫ t : ℝ, H0 w T t * BrSum θ T (Real.log (|t| / (2 * π))))
        - cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)
      = ((∫ t : ℝ, H0 w T t * BrSum θ T (Real.log (|t| / (2 * π))))
          - ∫ t : ℝ, H0 w T t
            * (Real.log (|t| / (2 * π)) ^ 3 * Jc / (3 * Real.log (ymol θ T))
              + Real.log (|t| / (2 * π)) ^ 2 * (P1c ^ 2 / 2)
              + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * I2c))
        + ((∫ t : ℝ, H0 w T t
            * (Real.log (|t| / (2 * π)) ^ 3 * Jc / (3 * Real.log (ymol θ T))
              + Real.log (|t| / (2 * π)) ^ 2 * (P1c ^ 2 / 2)
              + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * I2c))
          - cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have d1 : |(∫ t : ℝ, H0 w T t * BrSum θ T (Real.log (|t| / (2 * π))))
        - ∫ t : ℝ, H0 w T t
          * (Real.log (|t| / (2 * π)) ^ 3 * Jc / (3 * Real.log (ymol θ T))
            + Real.log (|t| / (2 * π)) ^ 2 * (P1c ^ 2 / 2)
            + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * I2c)|
      ≤ |C₁| * (C₃ * T * Real.log T ^ 2) := by
    rw [← integral_sub hI hm]
    have hb : ∀ t : ℝ, ‖H0 w T t * BrSum θ T (Real.log (|t| / (2 * π)))
          - H0 w T t * (Real.log (|t| / (2 * π)) ^ 3 * Jc / (3 * Real.log (ymol θ T))
            + Real.log (|t| / (2 * π)) ^ 2 * (P1c ^ 2 / 2)
            + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * I2c)‖
        ≤ |C₁| * (|H0 w T t| * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
          / Real.log (ymol θ T) ^ 2)) := by
      intro t
      rw [← mul_sub, Real.norm_eq_abs, abs_mul]
      have h := h₁ T hT1 (Real.log (|t| / (2 * π)))
      have hE : 0 ≤ (1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
          / Real.log (ymol θ T) ^ 2 := by positivity
      have h' : |BrSum θ T (Real.log (|t| / (2 * π)))
            - (Real.log (|t| / (2 * π)) ^ 3 * Jc / (3 * Real.log (ymol θ T))
              + Real.log (|t| / (2 * π)) ^ 2 * (P1c ^ 2 / 2)
              + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * I2c)|
          ≤ |C₁| * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
            / Real.log (ymol θ T) ^ 2) := by
        refine h.trans ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) hE
      calc |H0 w T t| * |BrSum θ T (Real.log (|t| / (2 * π)))
            - (Real.log (|t| / (2 * π)) ^ 3 * Jc / (3 * Real.log (ymol θ T))
              + Real.log (|t| / (2 * π)) ^ 2 * (P1c ^ 2 / 2)
              + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * I2c)|
          ≤ |H0 w T t| * (|C₁| * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
            / Real.log (ymol θ T) ^ 2)) := mul_le_mul_of_nonneg_left h' (abs_nonneg _)
        _ = |C₁| * (|H0 w T t| * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
            / Real.log (ymol θ T) ^ 2)) := by ring
    calc |∫ t : ℝ, (H0 w T t * BrSum θ T (Real.log (|t| / (2 * π)))
            - H0 w T t * (Real.log (|t| / (2 * π)) ^ 3 * Jc / (3 * Real.log (ymol θ T))
              + Real.log (|t| / (2 * π)) ^ 2 * (P1c ^ 2 / 2)
              + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * I2c))|
        ≤ ∫ t : ℝ, |C₁| * (|H0 w T t|
            * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
              / Real.log (ymol θ T) ^ 2)) := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_of_norm_le (i3.const_mul _) (Filter.Eventually.of_forall hb)
      _ = |C₁| * ∫ t : ℝ, |H0 w T t|
            * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
              / Real.log (ymol θ T) ^ 2) := integral_const_mul _ _
      _ ≤ |C₁| * (C₃ * T * Real.log T ^ 2) := mul_le_mul_of_nonneg_left a3 (abs_nonneg _)
  have d2 : |C₁| * (C₃ * T * Real.log T ^ 2) ≤ |C₁| * |C₃| * (T * Real.log T ^ 2) := by
    have : C₃ * T * Real.log T ^ 2 ≤ |C₃| * (T * Real.log T ^ 2) := by
      calc C₃ * T * Real.log T ^ 2 = C₃ * (T * Real.log T ^ 2) := by ring
        _ ≤ |C₃| * (T * Real.log T ^ 2) := mul_le_mul_of_nonneg_right (le_abs_self _) hTL
    calc |C₁| * (C₃ * T * Real.log T ^ 2) ≤ |C₁| * (|C₃| * (T * Real.log T ^ 2)) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = |C₁| * |C₃| * (T * Real.log T ^ 2) := by ring
  have d3 : C₂ * T * Real.log T ^ 2 ≤ |C₂| * (T * Real.log T ^ 2) := by
    calc C₂ * T * Real.log T ^ 2 = C₂ * (T * Real.log T ^ 2) := by ring
      _ ≤ |C₂| * (T * Real.log T ^ 2) := mul_le_mul_of_nonneg_right (le_abs_self _) hTL
  calc _ ≤ |C₁| * |C₃| * (T * Real.log T ^ 2) + |C₂| * (T * Real.log T ^ 2) :=
        add_le_add (d1.trans d2) (a2.trans d3)
    _ = (|C₁| * |C₃| + |C₂|) * T * Real.log T ^ 2 := by ring

end Distinct67.WPCSrc
end
end Src_Distinct67_WPC_SrcT2
