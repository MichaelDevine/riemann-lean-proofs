/- Public analytic layer from Kristian Muri Knausgård's Lean development "A formal proof, assuming the
   Riemann hypothesis, that at least 85.669% of the zeros of the Riemann zeta function are distinct"
   (28 November 2026, Apache-2.0), split by source section into modules for separate compilation.
   NOTICE.md reproduces the original notice and credits and records the one modified line.
   Redistributed by Michael Devine, mike@circumjovial.com, https://circumjovial.com
   SPDX-License-Identifier: Apache-2.0 -/
import PublicLayer005
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section Src_BHB_SW_LFacts

open Complex Set MeasureTheory Filter Topology DirichletCharacter
open scoped ComplexConjugate

noncomputable section

namespace BHB
namespace LFacts

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

omit [NeZero q] in
lemma inv_ne_one (hχ1 : χ ≠ 1) : χ⁻¹ ≠ 1 := by
  simpa [inv_eq_one] using hχ1

lemma LFunction_analyticOnNhd (hχ1 : χ ≠ 1) : AnalyticOnNhd ℂ χ.LFunction univ :=
  (differentiable_LFunction hχ1).differentiableOn.analyticOnNhd isOpen_univ

private lemma LFunction_conj_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    conj ((χ⁻¹).LFunction s) = χ.LFunction (conj s) := by
  have hs' : (1 : ℝ) < (conj s).re := by rwa [Complex.conj_re]
  rw [LFunction_eq_LSeries _ hs, LFunction_eq_LSeries _ hs']
  unfold LSeries
  calc (starRingEnd ℂ) (∑' n, LSeries.term (fun x : ℕ => (χ⁻¹) (x : ZMod q)) s n)
      = ∑' n, star (LSeries.term (fun x : ℕ => (χ⁻¹) (x : ZMod q)) s n) := tsum_star
    _ = ∑' n, LSeries.term (fun x : ℕ => χ (x : ZMod q)) ((starRingEnd ℂ) s) n := by
        congr 1
        funext n
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [LSeries.term]
        · have harg : ((n : ℂ)).arg ≠ Real.pi := by
            rw [Complex.natCast_arg]
            exact Ne.symm Real.pi_ne_zero
          have hpow : (n : ℂ) ^ (conj s) = conj ((n : ℂ) ^ s) := by
            have h := Complex.cpow_conj (n : ℂ) s harg
            rwa [Complex.conj_natCast] at h
          have hcoef : star ((χ⁻¹) ((n : ℕ) : ZMod q)) = χ ((n : ℕ) : ZMod q) := by
            have h := MulChar.star_apply' χ ((n : ℕ) : ZMod q)
            have h2 := congrArg star h
            rw [star_star] at h2
            exact h2.symm
          simp only [LSeries.term, hn.ne', if_false, star_div₀]
          rw [hcoef]
          simp only [← starRingEnd_apply]
          rw [hpow]

theorem LFunction_conj (hχ1 : χ ≠ 1) (s : ℂ) :
    χ.LFunction (conj s) = conj ((χ⁻¹).LFunction s) := by
  have hL : AnalyticOnNhd ℂ χ.LFunction univ := LFunction_analyticOnNhd hχ1
  have hLt : AnalyticOnNhd ℂ (fun z => conj ((χ⁻¹).LFunction (conj z))) univ := by
    refine DifferentiableOn.analyticOnNhd (fun z _ => ?_) isOpen_univ
    have hd : DifferentiableAt ℂ (χ⁻¹).LFunction (conj z) :=
      (differentiable_LFunction (inv_ne_one hχ1)) _
    have h3 := hd.conj_conj
    rw [Complex.conj_conj] at h3
    exact h3.differentiableWithinAt
  have hagree : χ.LFunction =ᶠ[nhds (2 : ℂ)] (fun z => conj ((χ⁻¹).LFunction (conj z))) := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by norm_num
    filter_upwards [hopen.mem_nhds h2] with z hz
    rw [LFunction_conj_of_one_lt_re (show (1:ℝ) < ((starRingEnd ℂ) z).re by simpa using hz),
      Complex.conj_conj]
  have heq := hL.eqOn_of_preconnected_of_eventuallyEq hLt isPreconnected_univ
    (mem_univ (2 : ℂ)) hagree
  have := heq (mem_univ (conj s))
  simpa using this

lemma sum_Ico_add_period_eq_zero (hχ1 : χ ≠ 1) (N : ℕ) :
    ∑ k ∈ Finset.Ico N (N + q), χ (k : ZMod q) = 0 := by
  rw [Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left]
  have hinj : ∀ a ∈ Finset.range q, ∀ b ∈ Finset.range q,
      ((N + a : ℕ) : ZMod q) = ((N + b : ℕ) : ZMod q) → a = b := by
    intro a ha b hb hab
    rw [Finset.mem_range] at ha hb
    have h := (ZMod.natCast_eq_natCast_iff' (N + a) (N + b) q).mp hab
    have h' : a % q = b % q := by
      have := Nat.ModEq.add_left_cancel' N (h : N + a ≡ N + b [MOD q])
      exact this
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'
  have himage : (Finset.range q).image (fun k : ℕ => ((N + k : ℕ) : ZMod q)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn (fun a ha b hb h => hinj a ha b hb h), Finset.card_range,
      ZMod.card]
  calc ∑ k ∈ Finset.range q, χ ((N + k : ℕ) : ZMod q)
      = ∑ a ∈ (Finset.range q).image (fun k : ℕ => ((N + k : ℕ) : ZMod q)), χ a :=
        (Finset.sum_image hinj).symm
    _ = ∑ a, χ a := by rw [himage]
    _ = 0 := MulChar.sum_eq_zero_of_ne_one hχ1

lemma sum_range_add_period (hχ1 : χ ≠ 1) (N : ℕ) :
    ∑ k ∈ Finset.range (N + q), χ (k : ZMod q) = ∑ k ∈ Finset.range N, χ (k : ZMod q) := by
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le N) (Nat.le_add_right N q),
    sum_Ico_add_period_eq_zero hχ1 N, add_zero, ← Finset.range_eq_Ico]

lemma sum_range_add_mul_period (hχ1 : χ ≠ 1) (N m : ℕ) :
    ∑ k ∈ Finset.range (N + q * m), χ (k : ZMod q) = ∑ k ∈ Finset.range N, χ (k : ZMod q) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, ← add_assoc, sum_range_add_period hχ1, ih]

lemma norm_sum_range_le (hχ1 : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ Finset.range n, χ (k : ZMod q)‖ ≤ (q : ℝ) - 1 := by
  have hn : n = n % q + q * (n / q) := (Nat.mod_add_div n q).symm
  rw [hn, sum_range_add_mul_period hχ1]
  have hlt : ((n % q : ℕ) : ℝ) + 1 ≤ q := by exact_mod_cast Nat.mod_lt n (NeZero.pos q)
  calc ‖∑ k ∈ Finset.range (n % q), χ (k : ZMod q)‖
      ≤ ∑ k ∈ Finset.range (n % q), ‖χ (k : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (n % q), (1 : ℝ) := Finset.sum_le_sum (fun k _ => χ.norm_le_one _)
    _ = ((n % q : ℕ) : ℝ) := by simp
    _ ≤ q - 1 := by linarith

theorem norm_sum_Icc_le (hχ1 : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q)‖ ≤ q := by
  have hsplit : ∑ k ∈ Finset.range (n + 1), χ (k : ZMod q)
      = χ ((0 : ℕ) : ZMod q) + ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
    congr 1
  have h1 := norm_sum_range_le hχ1 (n + 1)
  rw [hsplit] at h1
  have h0 : ‖χ ((0 : ℕ) : ZMod q)‖ ≤ 1 := χ.norm_le_one _
  calc ‖∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q)‖
      = ‖(χ ((0 : ℕ) : ZMod q) + ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q)) - χ ((0 : ℕ) : ZMod q)‖ := by
        congr 1; ring
    _ ≤ ‖χ ((0 : ℕ) : ZMod q) + ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q)‖ + ‖χ ((0 : ℕ) : ZMod q)‖ :=
        norm_sub_le _ _
    _ ≤ (q - 1) + 1 := add_le_add h1 h0
    _ = q := by ring

def abelKernel (χ : DirichletCharacter ℂ q) : ℝ → ℂ :=
  (Set.Ioi (1 : ℝ)).indicator fun t => ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod q)

lemma norm_abelKernel_le (hχ1 : χ ≠ 1) (t : ℝ) : ‖abelKernel χ t‖ ≤ q := by
  unfold abelKernel
  by_cases ht : t ∈ Set.Ioi (1 : ℝ)
  · rw [Set.indicator_of_mem ht]; exact norm_sum_Icc_le hχ1 _
  · rw [Set.indicator_of_notMem ht, norm_zero]; positivity

omit [NeZero q] in
lemma measurable_abelKernel : Measurable (abelKernel χ) := by
  unfold abelKernel
  refine Measurable.indicator ?_ measurableSet_Ioi
  exact (measurable_from_nat (f := fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q))).comp
    Nat.measurable_floor

lemma locallyIntegrable_abelKernel (hχ1 : χ ≠ 1) : LocallyIntegrable (abelKernel χ) := by
  rw [MeasureTheory.locallyIntegrable_iff]
  intro K hK
  refine Measure.integrableOn_of_bounded (M := (q : ℝ)) hK.measure_lt_top.ne
    measurable_abelKernel.aestronglyMeasurable ?_
  exact Eventually.of_forall (fun t => norm_abelKernel_le hχ1 t)

omit [NeZero q] in
lemma mellin_abelKernel (s : ℂ) :
    mellin (abelKernel χ) (-s)
      = ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1)) := by
  unfold mellin
  have hpt : ∀ t : ℝ, (t : ℂ) ^ (-s - 1) • abelKernel χ t
      = (Set.Ioi (1 : ℝ)).indicator
          (fun t : ℝ => (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1))) t := by
    intro t
    unfold abelKernel
    by_cases ht : t ∈ Set.Ioi (1 : ℝ)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, smul_eq_mul, mul_comm]
      congr 2; ring
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, smul_zero]
  simp_rw [hpt]
  rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi]
  norm_num

lemma differentiableAt_mellin_abelKernel (hχ1 : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z : ℂ => mellin (abelKernel χ) (-z)) s := by
  have htop : abelKernel χ =O[atTop] (fun t : ℝ => t ^ (-(0 : ℝ))) := by
    apply Asymptotics.IsBigO.of_bound (q : ℝ)
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [neg_zero, Real.rpow_zero, Real.norm_of_nonneg zero_le_one, mul_one]
    exact norm_abelKernel_le hχ1 t
  have hbot : abelKernel χ =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(-(s.re + 1)))) := by
    have hev : abelKernel χ =ᶠ[𝓝[>] 0] (fun _ => (0 : ℂ)) := by
      have : Set.Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
      filter_upwards [this] with t ht
      unfold abelKernel
      rw [Set.indicator_of_notMem]
      simp only [Set.mem_Ioi, not_lt]
      exact le_of_lt ht
    exact (Asymptotics.isBigO_zero _ _).congr' hev.symm EventuallyEq.rfl
  have h := mellin_differentiableAt_of_isBigO_rpow (E := ℂ) (a := 0) (b := -(s.re + 1))
    (f := abelKernel χ) (s := -s) ((locallyIntegrable_abelKernel hχ1).locallyIntegrableOn _)
    htop (by simpa using hs) hbot (by simp)
  exact h.comp s differentiableAt_id.neg

theorem LFunction_eq_mul_integral (hχ1 : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    χ.LFunction s = s * ∫ t in Set.Ioi (1 : ℝ),
      (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1)) := by
  set G : ℂ → ℂ := fun z => z * mellin (abelKernel χ) (-z) with hG
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hG_an : AnalyticOnNhd ℂ G {z : ℂ | 0 < z.re} := by
    apply DifferentiableOn.analyticOnNhd _ hopen
    intro z hz
    exact (differentiableAt_id.mul (differentiableAt_mellin_abelKernel hχ1 hz)).differentiableWithinAt
  have hL_an : AnalyticOnNhd ℂ χ.LFunction {z : ℂ | 0 < z.re} :=
    (LFunction_analyticOnNhd hχ1).mono (Set.subset_univ _)
  have heq : ∀ z : ℂ, 1 < z.re → χ.LFunction z = G z := by
    intro z hz
    have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖χ (k : ZMod q)‖) =O[atTop]
        fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
      apply Asymptotics.IsBigO.of_bound 1
      filter_upwards with n
      rw [Real.rpow_one, one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _),
        Real.norm_of_nonneg (Nat.cast_nonneg n)]
      calc ∑ k ∈ Finset.Icc 1 n, ‖χ (k : ZMod q)‖ ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ => χ.norm_le_one _
        _ = n := by simp
    rw [LFunction_eq_LSeries χ hz,
      LSeries_eq_mul_integral' (fun n : ℕ => χ (n : ZMod q)) zero_le_one hz hO]
    simp only [hG, mellin_abelKernel]
  have hpre : IsPreconnected {z : ℂ | 0 < z.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have h2 : (2 : ℂ) ∈ {z : ℂ | 0 < z.re} := by simp
  have hev : χ.LFunction =ᶠ[𝓝 2] G := by
    have : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [this] with z hz using heq z hz
  have hEq := hL_an.eqOn_of_preconnected_of_eventuallyEq hG_an hpre h2 hev hs
  rw [hEq]
  simp only [hG, mellin_abelKernel]

theorem norm_LFunction_le_of_re_pos (hχ1 : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    ‖χ.LFunction s‖ ≤ q * ‖s‖ / s.re := by
  rw [LFunction_eq_mul_integral hχ1 hs, norm_mul]
  have hmaj : IntegrableOn (fun t : ℝ => (q : ℝ) * t ^ (-(s.re + 1))) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
  have hint : ‖∫ t in Set.Ioi (1 : ℝ),
      (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1))‖ ≤ q / s.re := by
    calc ‖∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1))‖
        ≤ ∫ t in Set.Ioi (1 : ℝ), (q : ℝ) * t ^ (-(s.re + 1)) := by
          apply norm_integral_le_of_norm_le hmaj
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := lt_trans zero_lt_one ht
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
          have hre : (-(s + 1)).re = -(s.re + 1) := by simp
          rw [hre]
          exact mul_le_mul_of_nonneg_right (norm_sum_Icc_le hχ1 _) (by positivity)
      _ = q * ∫ t in Set.Ioi (1 : ℝ), t ^ (-(s.re + 1)) := integral_const_mul _ _
      _ = q / s.re := by
          rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
          have : -(s.re + 1) + 1 = -s.re := by ring
          rw [this]
          field_simp
  calc ‖s‖ * ‖∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1))‖
      ≤ ‖s‖ * (q / s.re) := by gcongr
    _ = q * ‖s‖ / s.re := by ring

theorem norm_LFunction_sub_one_le {s : ℂ} (hs : 2 ≤ s.re) :
    ‖χ.LFunction s - 1‖ ≤ Real.pi ^ 2 / 6 - 1 := by
  have hs1 : 1 < s.re := by linarith
  rw [LFunction_eq_LSeries χ hs1]
  set f : ℕ → ℂ := fun n => χ (n : ZMod q) with hf
  have hsum : Summable (LSeries.term f s) := LSeriesSummable_of_one_lt_re χ hs1
  have hsplit := hsum.sum_add_tsum_nat_add 2
  have h01 : ∑ i ∈ Finset.range 2, LSeries.term f s i = 1 := by
    simp [Finset.sum_range_succ, LSeries.term, hf]
  have hL : LSeries f s - 1 = ∑' i, LSeries.term f s (i + 2) := by
    rw [LSeries, ← hsplit, h01]; ring
  rw [hL]
  have hle : ∀ i : ℕ, ‖LSeries.term f s (i + 2)‖ ≤ 1 / ((i : ℝ) + 2) ^ 2 := by
    intro i
    have hpos : 0 < i + 2 := by omega
    rw [LSeries.term_of_ne_zero (by omega : i + 2 ≠ 0), norm_div,
      Complex.norm_natCast_cpow_of_pos hpos]
    have h1 : ‖f (i + 2)‖ ≤ 1 := χ.norm_le_one _
    have hbase : (1 : ℝ) ≤ ((i + 2 : ℕ) : ℝ) := by exact_mod_cast hpos
    have hpow : ((i + 2 : ℕ) : ℝ) ^ (2 : ℝ) ≤ ((i + 2 : ℕ) : ℝ) ^ s.re :=
      Real.rpow_le_rpow_of_exponent_le hbase hs
    rw [Real.rpow_two] at hpow
    have h2pos : (0 : ℝ) < ((i + 2 : ℕ) : ℝ) ^ 2 := by positivity
    have hσpos : (0 : ℝ) < ((i + 2 : ℕ) : ℝ) ^ s.re := by positivity
    calc ‖f (i + 2)‖ / ((i + 2 : ℕ) : ℝ) ^ s.re ≤ 1 / ((i + 2 : ℕ) : ℝ) ^ s.re :=
          div_le_div_of_nonneg_right h1 hσpos.le
      _ ≤ 1 / ((i + 2 : ℕ) : ℝ) ^ 2 := one_div_le_one_div_of_le h2pos hpow
      _ = 1 / ((i : ℝ) + 2) ^ 2 := by push_cast; ring
  have htwo : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have h := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
    norm_num [Finset.sum_range_succ] at h
    exact h.congr_fun fun n => by ring
  have hsum' : Summable (fun i => LSeries.term f s (i + 2)) := (summable_nat_add_iff 2).mpr hsum
  calc ‖∑' i, LSeries.term f s (i + 2)‖ ≤ ∑' i, ‖LSeries.term f s (i + 2)‖ :=
        norm_tsum_le_tsum_norm hsum'.norm
    _ ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 2) ^ 2 := hsum'.norm.tsum_le_tsum hle htwo.summable
    _ = Real.pi ^ 2 / 6 - 1 := htwo.tsum_eq

end LFacts
end BHB
end
end Src_BHB_SW_LFacts

section Src_BHB_SW_Basic

open Complex
open ArithmeticFunction (vonMangoldt)

noncomputable section

namespace BHB.SW

def ell (q : ℕ) (t : ℝ) : ℝ := Real.log ((q : ℝ) * (|t| + 2))

def psi {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n

def psi1 {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n * ((x : ℂ) - n)

open scoped Classical in

def mfac {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : ℝ := if χ ^ 2 = 1 then min |t| 1 else 1

def perronIntegrand {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ) (s : ℂ) : ℂ :=
  -(deriv χ.LFunction s / χ.LFunction s) * (x : ℂ) ^ (s + 1) / (s * (s + 1))

def prodChar {q₁ q₂ : ℕ} (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂) :
    DirichletCharacter ℂ (q₁ * q₂) :=
  DirichletCharacter.changeLevel (Dvd.intro q₂ rfl) χ₁ *
    DirichletCharacter.changeLevel (Dvd.intro_left q₁ rfl) χ₂

def siegelCoeff {q₁ q₂ : ℕ} (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂) :
    ArithmeticFunction ℂ :=
  χ₁.zetaMul * (toArithmeticFunction (fun n : ℕ => χ₂ n) *
    toArithmeticFunction (fun n : ℕ => prodChar χ₁ χ₂ n))

def siegelF {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (χ₁ : DirichletCharacter ℂ q₁)
    (χ₂ : DirichletCharacter ℂ q₂) (s : ℂ) : ℂ :=
  riemannZeta s * χ₁.LFunction s * χ₂.LFunction s * (prodChar χ₁ χ₂).LFunction s

def siegelLam {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (χ₁ : DirichletCharacter ℂ q₁)
    (χ₂ : DirichletCharacter ℂ q₂) : ℂ :=
  χ₁.LFunction 1 * χ₂.LFunction 1 * (prodChar χ₁ χ₂).LFunction 1

def zetaTimes : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1

def siegelH {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (χ₁ : DirichletCharacter ℂ q₁)
    (χ₂ : DirichletCharacter ℂ q₂) (s : ℂ) : ℂ :=
  zetaTimes s * χ₁.LFunction s * χ₂.LFunction s * (prodChar χ₁ χ₂).LFunction s

def siegelG {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (χ₁ : DirichletCharacter ℂ q₁)
    (χ₂ : DirichletCharacter ℂ q₂) : ℂ → ℂ :=
  dslope (siegelH χ₁ χ₂) 1

theorem two_le_level {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) : 2 ≤ q := by
  have h0 : q ≠ 0 := NeZero.ne q
  have h1 : q ≠ 1 := fun h => hχ (DirichletCharacter.level_one' χ h)
  omega

theorem ell_zero (q : ℕ) : ell q 0 = Real.log (2 * q) := by
  simp [ell, mul_comm]

theorem log_two_le_ell (q : ℕ) [NeZero q] (t : ℝ) : Real.log 2 ≤ ell q t := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have ht : 0 ≤ |t| := abs_nonneg t
  unfold ell
  apply Real.log_le_log (by norm_num)
  nlinarith

theorem log_four_le_ell {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (t : ℝ) :
    Real.log 4 ≤ ell q t := by
  have hq : (2 : ℝ) ≤ q := by exact_mod_cast two_le_level hχ
  have ht : 0 ≤ |t| := abs_nonneg t
  unfold ell
  apply Real.log_le_log (by norm_num)
  nlinarith

theorem one_lt_ell {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (t : ℝ) :
    1 < ell q t := by
  have h := log_four_le_ell hχ t
  have h4 : (1 : ℝ) < Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_gt_d9
    push_cast
    linarith
  linarith

theorem ell_le_ell (q : ℕ) [NeZero q] {t t' : ℝ} (h : |t| ≤ |t'|) : ell q t ≤ ell q t' := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have ht : 0 ≤ |t| := abs_nonneg t
  unfold ell
  apply Real.log_le_log (by positivity)
  gcongr

theorem mfac_nonneg {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : 0 ≤ mfac χ t := by
  unfold mfac
  split_ifs
  · exact le_min (abs_nonneg t) zero_le_one
  · exact zero_le_one

theorem mfac_le_one {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : mfac χ t ≤ 1 := by
  unfold mfac
  split_ifs
  · exact min_le_right _ _
  · exact le_rfl

theorem mfac_of_sq_ne_one {q : ℕ} {χ : DirichletCharacter ℂ q} (h : χ ^ 2 ≠ 1) (t : ℝ) :
    mfac χ t = 1 := by
  simp [mfac, h]

theorem mfac_of_sq_eq_one {q : ℕ} {χ : DirichletCharacter ℂ q} (h : χ ^ 2 = 1) (t : ℝ) :
    mfac χ t = min |t| 1 := by
  simp [mfac, h]

theorem prodChar_sq {q₁ q₂ : ℕ} {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (h₁ : χ₁ ^ 2 = 1) (h₂ : χ₂ ^ 2 = 1) : prodChar χ₁ χ₂ ^ 2 = 1 := by
  unfold prodChar
  rw [mul_pow, ← map_pow, ← map_pow, h₁, h₂, map_one, map_one, mul_one]

theorem siegelH_one {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (χ₁ : DirichletCharacter ℂ q₁)
    (χ₂ : DirichletCharacter ℂ q₂) : siegelH χ₁ χ₂ 1 = siegelLam χ₁ χ₂ := by
  simp [siegelH, siegelLam, zetaTimes]

theorem siegelH_of_ne_one {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (χ₁ : DirichletCharacter ℂ q₁)
    (χ₂ : DirichletCharacter ℂ q₂) {s : ℂ} (hs : s ≠ 1) :
    siegelH χ₁ χ₂ s = (s - 1) * siegelF χ₁ χ₂ s := by
  simp only [siegelH, siegelF, zetaTimes, Function.update_of_ne hs]
  ring

end BHB.SW
end
end Src_BHB_SW_Basic

section Src_BHB_SW_UpperBounds

open Complex

noncomputable section

namespace BHB.SW

set_option linter.unusedVariables false in

theorem sum_rpow_neg_le {σ : ℝ} (hσ : 0 ≤ σ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-σ) ≤ (N : ℝ) ^ (max (1 - σ) 0) * (1 + Real.log N) := by
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      (n : ℝ) ^ (-σ) ≤ (N : ℝ) ^ (max (1 - σ) 0) * (n : ℝ)⁻¹ := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h1
    have hn0 : (0 : ℝ) < n := by linarith
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast h2
    have e : (n : ℝ) ^ (-σ) = (n : ℝ) ^ (1 - σ) * (n : ℝ)⁻¹ := by
      rw [show -σ = (1 - σ) - 1 by ring, Real.rpow_sub_one hn0.ne', div_eq_mul_inv]
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (n : ℝ) ^ (1 - σ) ≤ (n : ℝ) ^ (max (1 - σ) 0) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left _ _)
      _ ≤ (N : ℝ) ^ (max (1 - σ) 0) := Real.rpow_le_rpow hn0.le hnN (le_max_right _ _)
  have hharm : ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ ≤ 1 + Real.log N := by
    have h := harmonic_le_one_add_log N
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using h
  calc ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-σ)
      ≤ ∑ n ∈ Finset.Icc 1 N, (N : ℝ) ^ (max (1 - σ) 0) * (n : ℝ)⁻¹ := Finset.sum_le_sum hterm
    _ = (N : ℝ) ^ (max (1 - σ) 0) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ (N : ℝ) ^ (max (1 - σ) 0) * (1 + Real.log N) :=
        mul_le_mul_of_nonneg_left hharm (Real.rpow_nonneg (Nat.cast_nonneg N) _)

theorem integrableOn_abel_integrand {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 < a) :
    MeasureTheory.IntegrableOn
      (fun u : ℝ => (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, χ k) * (u : ℂ) ^ (-(s + 1))) (Set.Ioi a) := by
  have hmaj : MeasureTheory.IntegrableOn (fun t : ℝ => (q : ℝ) * t ^ (-(s.re + 1))) (Set.Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) ha).const_mul _
  have hmeas : Measurable
      (fun u : ℝ => (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, χ k) * (u : ℂ) ^ (-(s + 1))) := by
    refine Measurable.mul ?_ ?_
    · exact (measurable_from_nat (f := fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q))).comp
        Nat.measurable_floor
    · exact Complex.measurable_ofReal.pow_const _
  refine MeasureTheory.Integrable.mono' hmaj hmeas.aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := lt_trans ha ht
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
  have hre : (-(s + 1)).re = -(s.re + 1) := by simp
  rw [hre]
  exact mul_le_mul_of_nonneg_right (BHB.LFacts.norm_sum_Icc_le hχ _) (by positivity)

theorem LFunction_eq_sum_add_tail {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) {N : ℕ} (hN : 1 ≤ N) :
    χ.LFunction s = ∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-s)
      - (∑ k ∈ Finset.Icc 1 N, χ k) * (N : ℂ) ^ (-s)
      + s * ∫ u in Set.Ioi (N : ℝ), (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, χ k) * (u : ℂ) ^ (-(s + 1)) := by
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs
  have hq2 : 2 ≤ q := two_le_level hχ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hc0 : χ ((0 : ℕ) : ZMod q) = 0 := by
    have : Fact (1 < q) := ⟨by omega⟩
    rw [Nat.cast_zero]
    exact MulChar.map_nonunit χ not_isUnit_zero

  have h₄ : ∀ n : ℕ, ∑ k ∈ Finset.Icc 0 n, χ (k : ZMod q) = ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q) := by
    intro n
    rw [← Finset.insert_Icc_add_one_left_eq_Icc n.zero_le, Finset.sum_insert (by simp), hc0,
      zero_add, zero_add]
  have h₅ : ∑ k ∈ Finset.Icc 0 N, ((k : ℝ) : ℂ) ^ (-s) * χ (k : ZMod q)
      = ∑ k ∈ Finset.Icc 1 N, χ (k : ZMod q) * (k : ℂ) ^ (-s) := by
    rw [← Finset.insert_Icc_add_one_left_eq_Icc N.zero_le, Finset.sum_insert (by simp), hc0,
      mul_zero, zero_add, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.ofReal_natCast, mul_comm]

  have hdiff : ∀ t ∈ Set.Icc (1 : ℝ) N, DifferentiableAt ℝ (fun x : ℝ => (x : ℂ) ^ (-s)) t :=
    fun t ht => differentiableAt_id.ofReal_cpow_const (zero_lt_one.trans_le ht.1).ne'
      (neg_ne_zero.mpr hs0)
  have hderiv : ∀ t : ℝ, 0 < t →
      deriv (fun x : ℝ => (x : ℂ) ^ (-s)) t = -s * (t : ℂ) ^ (-(s + 1)) := by
    intro t ht
    rw [Complex.deriv_ofReal_cpow_const ht.ne' (neg_ne_zero.mpr hs0)]
    congr 2
    ring
  have hderivint : MeasureTheory.IntegrableOn (deriv (fun x : ℝ => (x : ℂ) ^ (-s)))
      (Set.Icc (1 : ℝ) N) := by
    have hcont : ContinuousOn (fun t : ℝ => -s * (t : ℂ) ^ (-(s + 1))) (Set.Icc (1 : ℝ) N) := by
      refine ContinuousOn.mul continuousOn_const ?_
      intro t ht
      exact (Complex.continuousAt_ofReal_cpow_const _ _
        (Or.inr (zero_lt_one.trans_le ht.1).ne')).continuousWithinAt
    refine (hcont.integrableOn_compact isCompact_Icc).congr_fun ?_ measurableSet_Icc
    intro t ht
    exact (hderiv t (zero_lt_one.trans_le ht.1)).symm
  have habel := sum_mul_eq_sub_integral_mul₀' (fun k : ℕ => χ (k : ZMod q)) hc0 N hdiff hderivint
  rw [h₅, h₄] at habel
  have hint1 : ∫ t in Set.Ioc (1 : ℝ) N,
      deriv (fun x : ℝ => (x : ℂ) ^ (-s)) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, χ (k : ZMod q)
      = -s * ∫ t in Set.Ioc (1 : ℝ) N,
        (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc ?_
    intro t ht
    simp only
    rw [hderiv t (zero_lt_one.trans ht.1), h₄]
    ring
  rw [hint1] at habel

  have hI1 := integrableOn_abel_integrand hχ hs (zero_lt_one' ℝ)
  have hsplit : ∫ t in Set.Ioi (1 : ℝ),
      (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1))
      = (∫ t in Set.Ioc (1 : ℝ) N,
          (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1)))
        + ∫ t in Set.Ioi (N : ℝ),
          (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hN1]
    exact MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hI1.mono_set Set.Ioc_subset_Ioi_self) (hI1.mono_set (Set.Ioi_subset_Ioi hN1))
  rw [BHB.LFacts.LFunction_eq_mul_integral hχ hs, hsplit, mul_add]
  congr 1
  rw [habel, Complex.ofReal_natCast]
  ring

theorem norm_tail_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) {N : ℕ} (hN : 1 ≤ N) :
    ‖-(∑ k ∈ Finset.Icc 1 N, χ k) * (N : ℂ) ^ (-s)
      + s * ∫ u in Set.Ioi (N : ℝ), (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, χ k) * (u : ℂ) ^ (-(s + 1))‖
      ≤ q * (N : ℝ) ^ (-s.re) * (1 + ‖s‖ / s.re) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hNpow : (0 : ℝ) ≤ (N : ℝ) ^ (-s.re) := Real.rpow_nonneg hN0.le _
  have h1 : ‖-(∑ k ∈ Finset.Icc 1 N, χ k) * (N : ℂ) ^ (-s)‖ ≤ q * (N : ℝ) ^ (-s.re) := by
    rw [norm_mul, norm_neg, Complex.norm_natCast_cpow_of_pos (by omega), neg_re]
    exact mul_le_mul_of_nonneg_right (BHB.LFacts.norm_sum_Icc_le hχ N) hNpow
  have hmaj : MeasureTheory.IntegrableOn (fun t : ℝ => (q : ℝ) * t ^ (-(s.re + 1)))
      (Set.Ioi (N : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hN0).const_mul _
  have hint : ‖∫ u in Set.Ioi (N : ℝ), (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, χ k) * (u : ℂ) ^ (-(s + 1))‖
      ≤ q * (N : ℝ) ^ (-s.re) / s.re := by
    calc ‖∫ u in Set.Ioi (N : ℝ), (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, χ k) * (u : ℂ) ^ (-(s + 1))‖
        ≤ ∫ t in Set.Ioi (N : ℝ), (q : ℝ) * t ^ (-(s.re + 1)) := by
          apply MeasureTheory.norm_integral_le_of_norm_le hmaj
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := lt_trans hN0 ht
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
          have hre : (-(s + 1)).re = -(s.re + 1) := by simp
          rw [hre]
          exact mul_le_mul_of_nonneg_right (BHB.LFacts.norm_sum_Icc_le hχ _) (by positivity)
      _ = q * ∫ t in Set.Ioi (N : ℝ), t ^ (-(s.re + 1)) := MeasureTheory.integral_const_mul _ _
      _ = q * (N : ℝ) ^ (-s.re) / s.re := by
          rw [integral_Ioi_rpow_of_lt (by linarith) hN0]
          have : -(s.re + 1) + 1 = -s.re := by ring
          rw [this]
          field_simp
  calc ‖-(∑ k ∈ Finset.Icc 1 N, χ k) * (N : ℂ) ^ (-s)
        + s * ∫ u in Set.Ioi (N : ℝ), (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, χ k) * (u : ℂ) ^ (-(s + 1))‖
      ≤ ‖-(∑ k ∈ Finset.Icc 1 N, χ k) * (N : ℂ) ^ (-s)‖
        + ‖s * ∫ u in Set.Ioi (N : ℝ), (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, χ k) * (u : ℂ) ^ (-(s + 1))‖ :=
        norm_add_le _ _
    _ ≤ q * (N : ℝ) ^ (-s.re) + ‖s‖ * (q * (N : ℝ) ^ (-s.re) / s.re) := by
        exact add_le_add h1
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hint (norm_nonneg s)))
    _ = q * (N : ℝ) ^ (-s.re) * (1 + ‖s‖ / s.re) := by ring

theorem norm_LFunction_le : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ ≠ 1 → ∀ s : ℂ, 1 / 2 ≤ s.re →
      ‖χ.LFunction s‖ ≤ C * ((q : ℝ) * (|s.im| + 2)) ^ (max (1 - s.re) 0) * ell q s.im := by
  refine ⟨6, by norm_num, fun q _ χ hχ s hs => ?_⟩
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast two_le_level hχ
  have habs : 0 ≤ |s.im| := abs_nonneg s.im
  have hℓ : 1 < ell q s.im := one_lt_ell hχ s.im
  have hℓX : ell q s.im = Real.log ((q : ℝ) * (|s.im| + 2)) := rfl
  rw [hℓX] at hℓ ⊢
  have hX4 : (4 : ℝ) ≤ (q : ℝ) * (|s.im| + 2) := by nlinarith
  generalize hXdef : (q : ℝ) * (|s.im| + 2) = X at hX4 hℓ ⊢
  have hX0 : 0 < X := by linarith
  have hσ0 : 0 < s.re := by linarith
  generalize hμdef : max (1 - s.re) 0 = μ
  have hμ0 : 0 ≤ μ := hμdef ▸ le_max_right _ _
  have hμ1 : 1 - s.re ≤ μ := hμdef ▸ le_max_left _ _
  have hXμ : 0 < X ^ μ := Real.rpow_pos_of_pos hX0 _

  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌊X⌋₊ := ⟨_, rfl⟩
  have hN4 : 4 ≤ N := hNdef ▸ Nat.le_floor (by exact_mod_cast hX4)
  have hN1 : 1 ≤ N := by omega
  have hNX : (N : ℝ) ≤ X := hNdef ▸ Nat.floor_le hX0.le
  have hXN : X < N + 1 := hNdef ▸ Nat.lt_floor_add_one X
  have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  have hN0 : (0 : ℝ) < N := by linarith
  have hNμ : (N : ℝ) ^ μ ≤ X ^ μ := Real.rpow_le_rpow hN0.le hNX hμ0

  have hmain : ‖∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-s)‖ ≤ X ^ μ * (1 + Real.log X) := by
    calc ‖∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-s)‖
        ≤ ∑ n ∈ Finset.Icc 1 N, ‖χ n * (n : ℂ) ^ (-s)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-s.re) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 0 < n := (Finset.mem_Icc.mp hn).1
          rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn1, neg_re]
          calc ‖χ n‖ * (n : ℝ) ^ (-s.re) ≤ 1 * (n : ℝ) ^ (-s.re) :=
                mul_le_mul_of_nonneg_right (χ.norm_le_one _)
                  (Real.rpow_nonneg (Nat.cast_nonneg n) _)
            _ = (n : ℝ) ^ (-s.re) := one_mul _
      _ ≤ (N : ℝ) ^ (max (1 - s.re) 0) * (1 + Real.log N) := sum_rpow_neg_le hσ0.le hN1
      _ = (N : ℝ) ^ μ * (1 + Real.log N) := by rw [hμdef]
      _ ≤ X ^ μ * (1 + Real.log X) := by
          have hlog : Real.log N ≤ Real.log X := Real.log_le_log hN0 hNX
          have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
          exact mul_le_mul hNμ (by linarith) (by linarith) hXμ.le

  have htail := norm_tail_le hχ hσ0 hN1
  have hs_norm : ‖s‖ ≤ s.re + |s.im| := by
    have := Complex.norm_le_abs_re_add_abs_im s
    rwa [abs_of_pos hσ0] at this
  have h1 : 1 + ‖s‖ / s.re ≤ 2 * (|s.im| + 2) := by
    have : ‖s‖ / s.re ≤ 1 + 2 * |s.im| := by
      rw [div_le_iff₀ hσ0]
      nlinarith
    linarith
  have h2 : (N : ℝ) ^ (-s.re) * X ≤ 2 * X ^ μ := by
    have e : (N : ℝ) ^ (-s.re) = (N : ℝ) ^ (1 - s.re) / N := by
      rw [show -s.re = (1 - s.re) - 1 by ring, Real.rpow_sub_one hN0.ne']
    have hpow : (N : ℝ) ^ (1 - s.re) ≤ X ^ μ :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hμ1).trans hNμ
    have hpow0 : 0 ≤ (N : ℝ) ^ (1 - s.re) := Real.rpow_nonneg hN0.le _
    rw [e, div_mul_eq_mul_div, div_le_iff₀ hN0]
    calc (N : ℝ) ^ (1 - s.re) * X ≤ (N : ℝ) ^ (1 - s.re) * (2 * N) :=
          mul_le_mul_of_nonneg_left (by linarith) hpow0
      _ = 2 * (N : ℝ) ^ (1 - s.re) * N := by ring
      _ ≤ 2 * X ^ μ * N := by
          exact mul_le_mul_of_nonneg_right (by linarith) hN0.le
  have htail' : q * (N : ℝ) ^ (-s.re) * (1 + ‖s‖ / s.re) ≤ 4 * X ^ μ := by
    have hNpow : (0 : ℝ) ≤ (N : ℝ) ^ (-s.re) := Real.rpow_nonneg hN0.le _
    calc q * (N : ℝ) ^ (-s.re) * (1 + ‖s‖ / s.re)
        ≤ q * (N : ℝ) ^ (-s.re) * (2 * (|s.im| + 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * ((N : ℝ) ^ (-s.re) * ((q : ℝ) * (|s.im| + 2))) := by ring
      _ = 2 * ((N : ℝ) ^ (-s.re) * X) := by rw [hXdef]
      _ ≤ 2 * (2 * X ^ μ) := by linarith
      _ = 4 * X ^ μ := by ring
  rw [LFunction_eq_sum_add_tail hχ hσ0 hN1]
  have hlogX : 1 < Real.log X := hℓ
  calc ‖∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-s)
        - (∑ k ∈ Finset.Icc 1 N, χ k) * (N : ℂ) ^ (-s)
        + s * ∫ u in Set.Ioi (N : ℝ), (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, χ k) * (u : ℂ) ^ (-(s + 1))‖
      = ‖∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-s)
        + (-(∑ k ∈ Finset.Icc 1 N, χ k) * (N : ℂ) ^ (-s)
        + s * ∫ u in Set.Ioi (N : ℝ), (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, χ k) * (u : ℂ) ^ (-(s + 1)))‖ := by
        congr 1; ring
    _ ≤ X ^ μ * (1 + Real.log X) + 4 * X ^ μ :=
        (norm_add_le _ _).trans (add_le_add hmain (htail.trans htail'))
    _ ≤ 6 * X ^ μ * Real.log X := by nlinarith

theorem norm_LFunction_le_ell : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ s : ℂ, 1 - 1 / (2 * ell q s.im) ≤ s.re →
      ‖χ.LFunction s‖ ≤ C * ell q s.im := by
  obtain ⟨C, hC, h⟩ := norm_LFunction_le
  refine ⟨C * Real.exp (1 / 2), by positivity, fun q _ χ hχ s hs => ?_⟩
  have hℓ : 1 < ell q s.im := one_lt_ell hχ s.im
  have hℓ0 : 0 < ell q s.im := by linarith
  have hinv : 1 / (2 * ell q s.im) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hre : 1 / 2 ≤ s.re := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hX1 : 1 ≤ (q : ℝ) * (|s.im| + 2) := by nlinarith [abs_nonneg s.im]
  have hX : 0 < (q : ℝ) * (|s.im| + 2) := by linarith
  have hμ : max (1 - s.re) 0 ≤ 1 / (2 * ell q s.im) := max_le (by linarith) (by positivity)
  have hpow : ((q : ℝ) * (|s.im| + 2)) ^ (max (1 - s.re) 0) ≤ Real.exp (1 / 2) := by
    calc ((q : ℝ) * (|s.im| + 2)) ^ (max (1 - s.re) 0)
        ≤ ((q : ℝ) * (|s.im| + 2)) ^ (1 / (2 * ell q s.im)) :=
          Real.rpow_le_rpow_of_exponent_le hX1 hμ
      _ = Real.exp (Real.log ((q : ℝ) * (|s.im| + 2)) * (1 / (2 * ell q s.im))) :=
          Real.rpow_def_of_pos hX _
      _ = Real.exp (1 / 2) := by
          congr 1
          change ell q s.im * (1 / (2 * ell q s.im)) = 1 / 2
          field_simp
  calc ‖χ.LFunction s‖
      ≤ C * ((q : ℝ) * (|s.im| + 2)) ^ (max (1 - s.re) 0) * ell q s.im := h q χ hχ s hre
    _ ≤ C * Real.exp (1 / 2) * ell q s.im := by gcongr

theorem norm_deriv_LFunction_le : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ s : ℂ, 1 - 1 / (4 * ell q s.im) ≤ s.re →
      ‖deriv χ.LFunction s‖ ≤ C * ell q s.im ^ 2 := by
  obtain ⟨C, hC, h⟩ := norm_LFunction_le
  refine ⟨8 * Real.exp 1 * C, by positivity, fun q _ χ hχ s hs => ?_⟩
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast two_le_level hχ
  have habs : 0 ≤ |s.im| := abs_nonneg s.im
  have hℓ : 1 < ell q s.im := one_lt_ell hχ s.im
  have hℓX : ell q s.im = Real.log ((q : ℝ) * (|s.im| + 2)) := rfl
  have hX4 : (4 : ℝ) ≤ (q : ℝ) * (|s.im| + 2) := by nlinarith
  generalize hℓdef : ell q s.im = ℓ at hs hℓ hℓX ⊢
  have hℓ0 : 0 < ℓ := by linarith
  have hR0 : 0 < 1 / (4 * ℓ) := by positivity
  have hR4 : 1 / (4 * ℓ) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hRR : 1 / (4 * ℓ) + 1 / (4 * ℓ) = 1 / (2 * ℓ) := by field_simp; ring
  have h2ℓ : 1 / (2 * ℓ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hsphere : ∀ z ∈ Metric.sphere s (1 / (4 * ℓ)),
      ‖χ.LFunction z‖ ≤ C * Real.exp 1 * (2 * ℓ) := by
    intro z hz
    have hzs : ‖z - s‖ = 1 / (4 * ℓ) := by simpa [dist_eq_norm] using hz
    have hre : |z.re - s.re| ≤ 1 / (4 * ℓ) := by
      have := Complex.abs_re_le_norm (z - s)
      rwa [hzs, Complex.sub_re] at this
    have him : |z.im - s.im| ≤ 1 / (4 * ℓ) := by
      have := Complex.abs_im_le_norm (z - s)
      rwa [hzs, Complex.sub_im] at this
    have hzre : 1 - 1 / (2 * ℓ) ≤ z.re := by
      have := (abs_le.mp hre).1
      linarith
    have hzre2 : 1 / 2 ≤ z.re := by linarith
    have hzim : |z.im| ≤ |s.im| + 1 / 4 := by
      have h3 : |z.im| ≤ |z.im - s.im| + |s.im| := by
        have := abs_add_le (z.im - s.im) s.im
        simpa using this
      linarith
    have hzabs : 0 ≤ |z.im| := abs_nonneg z.im
    have hX'1 : 1 ≤ (q : ℝ) * (|z.im| + 2) := by nlinarith
    have hX'X : (q : ℝ) * (|z.im| + 2) ≤ ((q : ℝ) * (|s.im| + 2)) ^ 2 := by
      have h5 : (q : ℝ) * (|z.im| + 2) ≤ 2 * ((q : ℝ) * (|s.im| + 2)) := by nlinarith
      nlinarith
    have hℓ' : ell q z.im ≤ 2 * ℓ := by
      change Real.log ((q : ℝ) * (|z.im| + 2)) ≤ 2 * ℓ
      calc Real.log ((q : ℝ) * (|z.im| + 2))
          ≤ Real.log (((q : ℝ) * (|s.im| + 2)) ^ 2) := Real.log_le_log (by linarith) hX'X
        _ = 2 * ℓ := by rw [Real.log_pow, ← hℓX]; norm_num
    have hℓ'0 : 0 ≤ ell q z.im := (zero_le_one.trans (one_lt_ell hχ z.im).le)
    have hμ : max (1 - z.re) 0 ≤ 1 / (2 * ℓ) := max_le (by linarith) (by positivity)
    have hpow : ((q : ℝ) * (|z.im| + 2)) ^ (max (1 - z.re) 0) ≤ Real.exp 1 := by
      calc ((q : ℝ) * (|z.im| + 2)) ^ (max (1 - z.re) 0)
          ≤ ((q : ℝ) * (|z.im| + 2)) ^ (1 / (2 * ℓ)) :=
            Real.rpow_le_rpow_of_exponent_le hX'1 hμ
        _ ≤ (((q : ℝ) * (|s.im| + 2)) ^ 2) ^ (1 / (2 * ℓ)) :=
            Real.rpow_le_rpow (by linarith) hX'X (by positivity)
        _ = Real.exp (Real.log (((q : ℝ) * (|s.im| + 2)) ^ 2) * (1 / (2 * ℓ))) :=
            Real.rpow_def_of_pos (by positivity) _
        _ = Real.exp 1 := by
            congr 1
            rw [Real.log_pow, ← hℓX]
            push_cast
            field_simp
    have hpow0 : 0 ≤ ((q : ℝ) * (|z.im| + 2)) ^ (max (1 - z.re) 0) :=
      Real.rpow_nonneg (by linarith) _
    calc ‖χ.LFunction z‖
        ≤ C * ((q : ℝ) * (|z.im| + 2)) ^ (max (1 - z.re) 0) * ell q z.im := h q χ hχ z hzre2
      _ ≤ C * Real.exp 1 * (2 * ℓ) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hpow hC.le) hℓ' hℓ'0 (by positivity)
  have hd : DiffContOnCl ℂ χ.LFunction (Metric.ball s (1 / (4 * ℓ))) :=
    (DirichletCharacter.differentiable_LFunction hχ).diffContOnCl
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR0 hd hsphere
  calc ‖deriv χ.LFunction s‖ ≤ C * Real.exp 1 * (2 * ℓ) / (1 / (4 * ℓ)) := hcauchy
    _ = 8 * Real.exp 1 * C * ℓ ^ 2 := by field_simp; ring

theorem norm_LFunction_one_le_log : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ ≠ 1 → ‖χ.LFunction 1‖ ≤ C * Real.log (2 * q) := by
  obtain ⟨C, hC, h⟩ := norm_LFunction_le_ell
  refine ⟨C, hC, fun q _ χ hχ => ?_⟩
  have h1 := h q χ hχ 1 (by
    have := one_lt_ell hχ (1 : ℂ).im
    have h2 : 0 < 1 / (2 * ell q (1 : ℂ).im) := by positivity
    simp only [one_re]
    linarith)
  simpa [ell_zero] using h1

end BHB.SW
end
end Src_BHB_SW_UpperBounds

section Src_BHB_SW_TrivChar

open Complex

noncomputable section

namespace BHB.SW

theorem norm_LFunction_le_of_one_lt : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ), 1 < s.re → s.re ≤ 2 →
      ‖χ.LFunction s‖ ≤ C / (s.re - 1) := by
  obtain ⟨c, hc, hζ⟩ := ZetaNear1BndExact
  refine ⟨c, hc, ?_⟩
  intro q _ χ s hs hs2
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ s.re) :=
    Real.summable_one_div_nat_rpow.mpr hs
  have hterm : ∀ n : ℕ, ‖LSeries.term (fun n : ℕ => χ n) s n‖ ≤ 1 / (n : ℝ) ^ s.re := by
    intro n
    rw [LSeries.norm_term_eq]
    split_ifs with hn
    · positivity
    · gcongr
      exact χ.norm_le_one _
  have hsumn : Summable (fun n : ℕ => ‖LSeries.term (fun n : ℕ => χ n) s n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hterm hsum
  have h1 : ‖χ.LFunction s‖ ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ s.re := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs, LSeries]
    exact (norm_tsum_le_tsum_norm hsumn).trans (Summable.tsum_le_tsum hterm hsumn hsum)
  have h2 : ((∑' n : ℕ, 1 / (n : ℝ) ^ s.re : ℝ) : ℂ) = riemannZeta (s.re : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hs), Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg n),
      Complex.ofReal_natCast]
  have h3 : ∑' n : ℕ, 1 / (n : ℝ) ^ s.re = ‖riemannZeta (s.re : ℂ)‖ := by
    rw [← h2, Complex.norm_real, Real.norm_of_nonneg]
    exact tsum_nonneg fun n => by positivity
  rw [h3] at h1
  exact h1.trans (hζ s.re ⟨hs, hs2⟩)

theorem prod_primeFactors_one_add_inv_le (q : ℕ) (hq : 0 < q) :
    ∏ p ∈ q.primeFactors, (1 + (p : ℝ)⁻¹) ≤ 1 + Real.log q := by
  classical
  rw [Finset.prod_one_add]
  have hinj : Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p)
      (q.primeFactors.powerset : Set (Finset ℕ)) := by
    intro S hS T hT hST
    have hS' : ∀ p ∈ S, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp (Finset.mem_coe.mp hS) hp)
    have hT' : ∀ p ∈ T, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp (Finset.mem_coe.mp hT) hp)
    rw [← Nat.primeFactors_prod hS', ← Nat.primeFactors_prod hT']
    exact congrArg Nat.primeFactors hST
  have hrew : ∀ S ∈ q.primeFactors.powerset,
      ∏ p ∈ S, (p : ℝ)⁻¹ = (((∏ p ∈ S, p : ℕ) : ℝ))⁻¹ := by
    intro S _
    rw [Finset.prod_inv_distrib, Nat.cast_prod]
  rw [Finset.sum_congr rfl hrew, ← Finset.sum_image (f := fun d : ℕ => ((d : ℝ))⁻¹) hinj]
  have hsub : Finset.image (fun S : Finset ℕ => ∏ p ∈ S, p) q.primeFactors.powerset ⊆
      Finset.Icc 1 q := by
    intro d hd
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hd
    have hdvd : (∏ p ∈ S, p) ∣ q :=
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp hS)).trans
        (Nat.prod_primeFactors_dvd q)
    rw [Finset.mem_Icc]
    exact ⟨Nat.pos_of_dvd_of_pos hdvd hq, Nat.le_of_dvd hq hdvd⟩
  calc ∑ d ∈ Finset.image (fun S : Finset ℕ => ∏ p ∈ S, p) q.primeFactors.powerset, ((d : ℝ))⁻¹
      ≤ ∑ d ∈ Finset.Icc 1 q, ((d : ℝ))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)
    _ = (harmonic q : ℝ) := by
        rw [harmonic_eq_sum_Icc]
        push_cast
        rfl
    _ ≤ 1 + Real.log q := harmonic_le_one_add_log q

theorem norm_riemannZeta_le_near_one_line : ∃ C : ℝ, 0 < C ∧ ∀ σ u : ℝ, 1 < σ → σ ≤ 2 → u ≠ 0 →
    ‖riemannZeta (σ + u * I)‖ ≤ C * Real.log (|u| + 2) / min |u| 1 := by
  obtain ⟨A, hA, C₂, hC₂, hbig⟩ := ZetaUpperBnd
  refine ⟨10 + C₂, by positivity, ?_⟩
  intro σ u hσ hσ2 hu
  have hu0 : 0 < |u| := abs_pos.mpr hu
  have hmin0 : 0 < min |u| 1 := lt_min hu0 one_pos
  have hlog2 : Real.log 2 ≤ Real.log (|u| + 2) := Real.log_le_log (by norm_num) (by linarith)
  have hl2 := Real.log_two_gt_d9
  rcases le_or_gt |u| 4 with h4 | h4
  ·
    have hre : ((σ : ℂ) + u * I).re = σ := by simp
    have him : ((σ : ℂ) + u * I).im = u := by simp
    generalize (σ : ℂ) + u * I = s at hre him ⊢
    have hs1 : s ≠ 1 := by
      intro h
      apply hu
      rw [← him, h, Complex.one_im]
    have h := Zeta23.RvM.norm_riemannZeta_le_of_re_pos (s := s) (by rw [hre]; linarith) hs1
    have h1 : |u| ≤ ‖1 - s‖ := by
      have := Complex.abs_im_le_norm (1 - s)
      rwa [Complex.sub_im, Complex.one_im, him, zero_sub, abs_neg] at this
    have h2 : ‖s‖ ≤ σ + |u| := by
      calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
        _ = σ + |u| := by rw [hre, him, abs_of_pos (by linarith)]
    have h3 : ‖s‖ / s.re ≤ 5 := by
      rw [hre, div_le_iff₀ (by linarith)]
      linarith
    have h4' : 1 / ‖1 - s‖ ≤ 1 / |u| := one_div_le_one_div_of_le hu0 h1
    have h5 : 1 / |u| ≤ 1 / min |u| 1 := one_div_le_one_div_of_le hmin0 (min_le_left _ _)
    have h6 : (1 : ℝ) ≤ 1 / min |u| 1 := by
      rw [le_div_iff₀ hmin0, one_mul]
      exact min_le_right _ _
    have h7 : (13 / 2 : ℝ) ≤ (10 + C₂) * Real.log (|u| + 2) := by nlinarith
    calc ‖riemannZeta s‖ ≤ 1 / 2 + 1 / ‖1 - s‖ + ‖s‖ / s.re := h
      _ ≤ 13 / 2 * (1 / min |u| 1) := by linarith
      _ ≤ (10 + C₂) * Real.log (|u| + 2) * (1 / min |u| 1) := by gcongr
      _ = (10 + C₂) * Real.log (|u| + 2) / min |u| 1 := by ring
  ·
    have hlogu : 0 < Real.log |u| := Real.log_pos (by linarith)
    have hσA : 1 - A / Real.log |u| ≤ σ := by
      have := div_pos hA.1 hlogu
      linarith
    have h := hbig σ u (by linarith) ⟨hσA, hσ2⟩
    have hmin : min |u| 1 = 1 := min_eq_right (by linarith)
    have hmono : Real.log |u| ≤ Real.log (|u| + 2) := Real.log_le_log hu0 (by linarith)
    rw [hmin, div_one]
    calc ‖riemannZeta (σ + u * I)‖ ≤ C₂ * Real.log |u| := h
      _ ≤ C₂ * Real.log (|u| + 2) := by gcongr
      _ ≤ (10 + C₂) * Real.log (|u| + 2) := by nlinarith

theorem norm_LFunction_one_le : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (σ u : ℝ),
    1 < σ → σ ≤ 2 → u ≠ 0 →
      ‖(1 : DirichletCharacter ℂ q).LFunction (σ + u * I)‖ ≤ C * ell q u ^ 2 / min |u| 1 := by
  obtain ⟨C₃, hC₃, hζ⟩ := norm_riemannZeta_le_near_one_line
  refine ⟨2 * C₃, by positivity, ?_⟩
  intro q _ σ u hσ hσ2 hu
  have hq : 0 < q := NeZero.pos q
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hu0 : 0 < |u| := abs_pos.mpr hu
  have hmin0 : 0 < min |u| 1 := lt_min hu0 one_pos

  have hell : ell q u = Real.log q + Real.log (|u| + 2) := by
    unfold ell
    rw [Real.log_mul (by positivity) (by positivity)]
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg hq1
  have hlog2 : Real.log 2 ≤ Real.log (|u| + 2) := Real.log_le_log (by norm_num) (by linarith)
  have hl2 := Real.log_two_gt_d9
  have hA : 1 + Real.log q ≤ 2 * ell q u := by rw [hell]; linarith
  have hB : Real.log (|u| + 2) ≤ ell q u := by rw [hell]; linarith
  have hell0 : 0 < ell q u := by rw [hell]; linarith
  have hζ' := hζ σ u hσ hσ2 hu
  have hre : ((σ : ℂ) + u * I).re = σ := by simp
  have him : ((σ : ℂ) + u * I).im = u := by simp
  generalize (σ : ℂ) + u * I = s at hre him hζ' ⊢
  have hs1 : s ≠ 1 := by
    intro h
    apply hu
    rw [← him, h, Complex.one_im]
  have hL : (1 : DirichletCharacter ℂ q).LFunction s =
      (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))) * riemannZeta s :=
    DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs1
  have hprod : ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))‖ ≤ 1 + Real.log q := by
    rw [norm_prod]
    refine (Finset.prod_le_prod (fun p _ => norm_nonneg _) ?_).trans
      (prod_primeFactors_one_add_inv_le q hq)
    intro p hp
    have hp2 : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp2.one_lt.le
    calc ‖1 - (p : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-s)‖ := norm_sub_le _ _
      _ = 1 + (p : ℝ) ^ (-σ) := by
          rw [norm_one, Complex.norm_natCast_cpow_of_pos hp2.pos, Complex.neg_re, hre]
      _ ≤ 1 + (p : ℝ) ^ (-1 : ℝ) := by
          have := Real.rpow_le_rpow_of_exponent_le hp1 (show -σ ≤ (-1 : ℝ) by linarith)
          linarith
      _ = 1 + (p : ℝ)⁻¹ := by rw [Real.rpow_neg_one]
  calc ‖(1 : DirichletCharacter ℂ q).LFunction s‖
      = ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))‖ * ‖riemannZeta s‖ := by rw [hL, norm_mul]
    _ ≤ (2 * ell q u) * (C₃ * ell q u / min |u| 1) := by
        gcongr
        · exact hprod.trans hA
        · exact hζ'.trans (by gcongr)
    _ = 2 * C₃ * ell q u ^ 2 / min |u| 1 := by ring

end BHB.SW
end
end Src_BHB_SW_TrivChar

section Src_BHB_SW_ZeroFree

open Complex

noncomputable section

namespace BHB.SW

theorem pow_four_ge_of_three_four_one {A B L s C D : ℝ} (hs : 0 < s) (hC : 0 < C) (hD : 0 < D)
    (hA0 : 0 ≤ A) (hA : A ≤ C / s) (hB0 : 0 ≤ B) (hB : B ≤ D)
    (h : 1 ≤ A ^ 3 * L ^ 4 * B) : s ^ 3 / (C ^ 3 * D) ≤ L ^ 4 := by
  have hA3 : A ^ 3 ≤ (C / s) ^ 3 := pow_le_pow_left₀ hA0 hA 3
  have hL4 : 0 ≤ L ^ 4 := by positivity
  have hCs : 0 ≤ (C / s) ^ 3 := by positivity
  have h1 : A ^ 3 * L ^ 4 * B ≤ (C / s) ^ 3 * L ^ 4 * D := by
    apply mul_le_mul (mul_le_mul_of_nonneg_right hA3 hL4) hB hB0 (by positivity)
  have h2 : 1 ≤ (C / s) ^ 3 * L ^ 4 * D := le_trans h h1
  have h3 : (C / s) ^ 3 * L ^ 4 * D * s ^ 3 = L ^ 4 * (C ^ 3 * D) := by
    field_simp
  have hs3 : 0 < s ^ 3 := by positivity
  rw [div_le_iff₀ (by positivity)]
  calc s ^ 3 = 1 * s ^ 3 := (one_mul _).symm
    _ ≤ (C / s) ^ 3 * L ^ 4 * D * s ^ 3 := mul_le_mul_of_nonneg_right h2 hs3.le
    _ = L ^ 4 * (C ^ 3 * D) := h3

theorem three_four_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {σ : ℝ} (hσ : 1 < σ)
    (t : ℝ) :
    1 ≤ ‖(1 : DirichletCharacter ℂ q).LFunction (σ : ℂ)‖ ^ 3 * ‖χ.LFunction (σ + t * I)‖ ^ 4
      * ‖(χ ^ 2).LFunction (σ + ((2 * t : ℝ) : ℂ) * I)‖ := by
  have h := χ.norm_LFunction_product_ge_one (x := σ - 1) (by linarith) t
  rw [norm_mul, norm_mul, norm_pow, norm_pow] at h
  have e1 : (1 : ℂ) + ((σ - 1 : ℝ) : ℂ) = (σ : ℂ) := by
    push_cast
    ring
  rw [e1] at h
  have e2 : (σ : ℂ) + I * t = σ + t * I := by ring
  have e3 : (σ : ℂ) + 2 * I * t = σ + ((2 * t : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [e2, e3] at h
  exact h

theorem ell_two_mul_le (q : ℕ) [NeZero q] (t : ℝ) : ell q (2 * t) ≤ 2 * ell q t := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have ht : 0 ≤ |t| := abs_nonneg t
  have hX : 2 ≤ (q : ℝ) * (|t| + 2) := by nlinarith
  have h2 : 2 * Real.log ((q : ℝ) * (|t| + 2)) = Real.log (((q : ℝ) * (|t| + 2)) ^ 2) := by
    rw [Real.log_pow]
    norm_num
  unfold ell
  rw [abs_mul, abs_two, h2]
  apply Real.log_le_log (by positivity)
  nlinarith

theorem ell_pos (q : ℕ) [NeZero q] (t : ℝ) : 0 < ell q t :=
  lt_of_lt_of_le (Real.log_pos (by norm_num)) (log_two_le_ell q t)

theorem norm_LFunction_ge_of_one_lt : ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (σ t : ℝ), 1 < σ → σ ≤ 2 →
      c * (σ - 1) ≤ ‖χ.LFunction (σ + t * I)‖ := by
  obtain ⟨C, hC, hT1⟩ := norm_LFunction_le_of_one_lt
  refine ⟨1 / C, by positivity, fun q _ χ σ t hσ hσ2 => ?_⟩
  have h341 := three_four_one χ hσ t
  have hre1 : ((σ : ℂ)).re = σ := ofReal_re σ
  have hre2 : ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I).re = σ := by simp
  have hA := hT1 q (1 : DirichletCharacter ℂ q) (σ : ℂ) (by rw [hre1]; exact hσ)
    (by rw [hre1]; exact hσ2)
  have hB := hT1 q (χ ^ 2) ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) (by rw [hre2]; exact hσ)
    (by rw [hre2]; exact hσ2)
  rw [hre1] at hA
  rw [hre2] at hB
  have hs : 0 < σ - 1 := by linarith
  have key := pow_four_ge_of_three_four_one hs hC (div_pos hC hs) (norm_nonneg _) hA
    (norm_nonneg _) hB h341
  have e : (σ - 1) ^ 3 / (C ^ 3 * (C / (σ - 1))) = (1 / C * (σ - 1)) ^ 4 := by
    field_simp
  rw [e] at key
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) (by norm_num)).mp key

theorem norm_LFunction_pow_four_ge : ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ σ t : ℝ, 1 < σ → σ ≤ 2 →
      c ^ 4 * ((σ - 1) ^ 3 * mfac χ t / ell q t ^ 2) ≤ ‖χ.LFunction (σ + t * I)‖ ^ 4 := by
  obtain ⟨C, hC, hT1⟩ := norm_LFunction_le_of_one_lt
  obtain ⟨C₁, hC₁, hU1⟩ := norm_LFunction_le_ell
  obtain ⟨C₄, hC₄, hT4⟩ := norm_LFunction_one_le
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = C ^ 3 * (2 * C₁ + 4 * C₄) := ⟨_, rfl⟩
  have hK0 : 0 < K := by
    rw [hK]
    positivity
  have hKA : C ^ 3 * (2 * C₁) ≤ K := by
    rw [hK]
    have : 0 ≤ C ^ 3 * (4 * C₄) := by positivity
    nlinarith
  have hKB : C ^ 3 * (4 * C₄) ≤ K := by
    rw [hK]
    have : 0 ≤ C ^ 3 * (2 * C₁) := by positivity
    nlinarith
  have hc0 : 0 < min 1 (1 / K) := by positivity
  have hc4 : (min 1 (1 / K)) ^ 4 ≤ 1 / K :=
    le_trans (pow_le_of_le_one hc0.le (min_le_left _ _) (by norm_num)) (min_le_right _ _)
  refine ⟨min 1 (1 / K), hc0, fun q _ χ hχ σ t hσ hσ2 => ?_⟩
  generalize min 1 (1 / K) = c at hc0 hc4
  have hℓ1 : 1 < ell q t := one_lt_ell hχ t
  have hm0 : 0 ≤ mfac χ t := mfac_nonneg χ t
  have hs : 0 < σ - 1 := by linarith
  have h341 := three_four_one χ hσ t
  have hre1 : ((σ : ℂ)).re = σ := ofReal_re σ
  have hre2 : ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I).re = σ := by simp
  have him2 : ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I).im = 2 * t := by simp
  have hA := hT1 q (1 : DirichletCharacter ℂ q) (σ : ℂ) (by rw [hre1]; exact hσ)
    (by rw [hre1]; exact hσ2)
  rw [hre1] at hA
  have hℓ2 : ell q (2 * t) ≤ 2 * ell q t := ell_two_mul_le q t
  have hℓ2pos : 0 < ell q (2 * t) := ell_pos q (2 * t)

  suffices hmain : 1 / K * ((σ - 1) ^ 3 * mfac χ t / ell q t ^ 2)
      ≤ ‖χ.LFunction (σ + t * I)‖ ^ 4 by
    refine le_trans ?_ hmain
    apply mul_le_mul_of_nonneg_right hc4
    positivity
  generalize ell q t = ℓ at *
  have hℓ0 : 0 < ℓ := by linarith
  by_cases hsq : χ ^ 2 = 1
  ·
    have hm : mfac χ t = min |t| 1 := mfac_of_sq_eq_one hsq t
    by_cases ht : t = 0
    · have : mfac χ t = 0 := by
        rw [hm, ht]
        simp
      rw [this]
      simp only [mul_zero, zero_div]
      positivity
    · have habs : 0 < |t| := abs_pos.mpr ht
      have hmpos : 0 < mfac χ t := by
        rw [hm]
        exact lt_min habs one_pos
      have hB := hT4 q σ (2 * t) hσ hσ2 (by simpa using ht)
      rw [← hsq] at hB
      have hmin : mfac χ t ≤ min |2 * t| 1 := by
        rw [hm]
        apply min_le_min_right
        rw [abs_mul, abs_two]
        linarith
      have hB' : ‖(χ ^ 2).LFunction ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)‖
          ≤ C₄ * (2 * ℓ) ^ 2 / mfac χ t := by
        refine le_trans hB ?_
        have h1 : ell q (2 * t) ^ 2 ≤ (2 * ℓ) ^ 2 := pow_le_pow_left₀ hℓ2pos.le hℓ2 2
        calc C₄ * ell q (2 * t) ^ 2 / min |2 * t| 1
            ≤ C₄ * (2 * ℓ) ^ 2 / min |2 * t| 1 := by gcongr
          _ ≤ C₄ * (2 * ℓ) ^ 2 / mfac χ t :=
            div_le_div_of_nonneg_left (by positivity) hmpos hmin
      have hD : 0 < C₄ * (2 * ℓ) ^ 2 / mfac χ t := by positivity
      have key := pow_four_ge_of_three_four_one hs hC hD (norm_nonneg _) hA
        (norm_nonneg _) hB' h341
      refine le_trans ?_ key
      have e : (σ - 1) ^ 3 / (C ^ 3 * (C₄ * (2 * ℓ) ^ 2 / mfac χ t))
          = 1 / (C ^ 3 * (4 * C₄)) * ((σ - 1) ^ 3 * mfac χ t / ℓ ^ 2) := by
        field_simp
        ring
      rw [e]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact one_div_le_one_div_of_le (by positivity) hKB
  ·
    have hm : mfac χ t = 1 := mfac_of_sq_ne_one hsq t
    rw [hm]
    have hB := hU1 q (χ ^ 2) hsq ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) (by
      rw [hre2, him2]
      have : 0 < 1 / (2 * ell q (2 * t)) := by positivity
      linarith)
    rw [him2] at hB
    have hB' : ‖(χ ^ 2).LFunction ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)‖ ≤ C₁ * (2 * ℓ) :=
      le_trans hB (by gcongr)
    have hD : 0 < C₁ * (2 * ℓ) := by positivity
    have key := pow_four_ge_of_three_four_one hs hC hD (norm_nonneg _) hA
      (norm_nonneg _) hB' h341
    refine le_trans ?_ key
    have e : (σ - 1) ^ 3 / (C ^ 3 * (C₁ * (2 * ℓ)))
        = 1 / (C ^ 3 * (2 * C₁)) * ((σ - 1) ^ 3 * 1 / ℓ) := by
      field_simp
    rw [e]
    have h1 : (σ - 1) ^ 3 * 1 / ℓ ^ 2 ≤ (σ - 1) ^ 3 * 1 / ℓ := by
      apply div_le_div_of_nonneg_left (by positivity) hℓ0
      nlinarith
    calc 1 / K * ((σ - 1) ^ 3 * 1 / ℓ ^ 2)
        ≤ 1 / (C ^ 3 * (2 * C₁)) * ((σ - 1) ^ 3 * 1 / ℓ ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact one_div_le_one_div_of_le (by positivity) hKA
      _ ≤ 1 / (C ^ 3 * (2 * C₁)) * ((σ - 1) ^ 3 * 1 / ℓ) := by
          apply mul_le_mul_of_nonneg_left h1 (by positivity)

theorem norm_LFunction_ge_near_one_line : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ σ t : ℝ,
      1 - c * mfac χ t / ell q t ^ 10 ≤ σ → σ ≤ 2 →
        c * mfac χ t / ell q t ^ 8 ≤ ‖χ.LFunction (σ + t * I)‖ := by
  obtain ⟨cZ, hcZ, hZ1⟩ := norm_LFunction_pow_four_ge
  obtain ⟨C₂, hC₂, hU2⟩ := norm_deriv_LFunction_le

  obtain ⟨κ, hκ0, hκ2, hκC⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 2 ∧ κ ≤ cZ / (4 * C₂) :=
    ⟨min (1 / 2) (cZ / (4 * C₂)), by positivity, min_le_left _ _, min_le_right _ _⟩
  have hκ4 : κ ^ 4 ≤ 1 / 4 := by
    have h1 : κ ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ hκ0.le hκ2 4
    norm_num at h1
    linarith
  have hκC' : 4 * C₂ * κ ≤ cZ := by
    rw [le_div_iff₀ (by positivity)] at hκC
    linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min (κ ^ 4) (cZ * κ ^ 3 / 2) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    positivity
  have hcA : c ≤ κ ^ 4 := by
    rw [hc]
    exact min_le_left _ _
  have hcB : c ≤ cZ * κ ^ 3 / 2 := by
    rw [hc]
    exact min_le_right _ _
  refine ⟨c, hc0, by linarith, fun q _ χ hχ σ t hσ hσ2 => ?_⟩
  have hℓ1 : 1 < ell q t := one_lt_ell hχ t
  have hm0 : 0 ≤ mfac χ t := mfac_nonneg χ t
  have hm1 : mfac χ t ≤ 1 := mfac_le_one χ t
  have hZ1' : ∀ σ' : ℝ, 1 < σ' → σ' ≤ 2 →
      cZ ^ 4 * ((σ' - 1) ^ 3 * mfac χ t / ell q t ^ 2) ≤ ‖χ.LFunction (σ' + t * I)‖ ^ 4 :=
    fun σ' => hZ1 q χ hχ σ' t
  have hU2' : ∀ z : ℂ, z.im = t → 1 - 1 / (4 * ell q t) ≤ z.re →
      ‖deriv χ.LFunction z‖ ≤ C₂ * ell q t ^ 2 := by
    intro z hz hre
    have := hU2 q χ hχ z (by rw [hz]; exact hre)
    rwa [hz] at this
  have hdiff : Differentiable ℂ χ.LFunction := DirichletCharacter.differentiable_LFunction hχ
  generalize ell q t = ℓ at *
  generalize mfac χ t = m at *
  have hℓ0 : 0 < ℓ := by linarith
  have p2 : 0 < ℓ ^ 2 := by positivity
  have p8 : 0 < ℓ ^ 8 := by positivity
  have p10 : 0 < ℓ ^ 10 := by positivity
  rcases hm0.eq_or_lt with hm | hm
  · rw [← hm]
    simp only [mul_zero, zero_div]
    exact norm_nonneg _
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = κ ^ 4 * m / ℓ ^ 10 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    positivity
  have hδ4 : δ ≤ 1 / (4 * ℓ) := by
    rw [hδ, div_le_div_iff₀ p10 (by positivity)]
    have h1 : ℓ ≤ ℓ ^ 10 := by
      calc ℓ = ℓ ^ 1 := (pow_one ℓ).symm
        _ ≤ ℓ ^ 10 := pow_le_pow_right₀ hℓ1.le (by norm_num)
    have h2 : κ ^ 4 * m ≤ 1 / 4 := by nlinarith [pow_pos hκ0 4]
    nlinarith
  have hδ1 : δ ≤ 1 / 4 := by
    refine le_trans hδ4 ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hσδ : 1 - δ ≤ σ := by
    have : c * m / ℓ ^ 10 ≤ δ := by
      rw [hδ]
      gcongr
    linarith
  have hδℓ : δ * ℓ ^ 2 = κ ^ 4 * (m / ℓ ^ 8) := by
    rw [hδ]
    field_simp

  have hright : ∀ σ' : ℝ, 1 + δ ≤ σ' → σ' ≤ 2 →
      cZ * κ ^ 3 * (m / ℓ ^ 8) ≤ ‖χ.LFunction (σ' + t * I)‖ := by
    intro σ' h1 h2
    have h4 := hZ1' σ' (by linarith) h2
    refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _)
      (by norm_num : (4 : ℕ) ≠ 0)).mp ?_
    calc (cZ * κ ^ 3 * (m / ℓ ^ 8)) ^ 4 = cZ ^ 4 * (δ ^ 3 * m / ℓ ^ 2) := by
          rw [hδ]
          field_simp
      _ ≤ cZ ^ 4 * ((σ' - 1) ^ 3 * m / ℓ ^ 2) := by
          have : δ ^ 3 ≤ (σ' - 1) ^ 3 := pow_le_pow_left₀ hδ0.le (by linarith) 3
          gcongr
      _ ≤ _ := h4
  have hP : 0 < m / ℓ ^ 8 := by positivity
  have hfin : c * m / ℓ ^ 8 ≤ cZ * κ ^ 3 * (m / ℓ ^ 8) / 2 := by
    calc c * m / ℓ ^ 8 = c * (m / ℓ ^ 8) := by ring
      _ ≤ cZ * κ ^ 3 / 2 * (m / ℓ ^ 8) := by gcongr
      _ = _ := by ring
  have hQ : 0 ≤ cZ * κ ^ 3 * (m / ℓ ^ 8) := by positivity
  by_cases hcase : 1 + δ ≤ σ
  · have := hright σ hcase hσ2
    linarith
  ·
    have hcase' : σ < 1 + δ := not_le.mp hcase
    have hR := hright (1 + δ) le_rfl (by linarith)
    have hre : ∀ x : ℝ, ((x : ℂ) + t * I).re = x := by
      intro x
      simp
    have him : ∀ x : ℝ, ((x : ℂ) + t * I).im = t := by
      intro x
      simp
    have hconv : Convex ℝ ({z : ℂ | 1 - 1 / (4 * ℓ) ≤ z.re} ∩
        ({z : ℂ | z.im ≤ t} ∩ {z : ℂ | t ≤ z.im})) :=
      (convex_halfSpace_re_ge _).inter
        ((convex_halfSpace_im_le _).inter (convex_halfSpace_im_ge _))
    have hmem : ∀ x : ℝ, 1 - δ ≤ x → ((x : ℂ) + t * I) ∈ ({z : ℂ | 1 - 1 / (4 * ℓ) ≤ z.re} ∩
        ({z : ℂ | z.im ≤ t} ∩ {z : ℂ | t ≤ z.im})) := by
      intro x hx
      refine ⟨?_, ?_, ?_⟩
      · show 1 - 1 / (4 * ℓ) ≤ ((x : ℂ) + t * I).re
        rw [hre]
        linarith
      · show ((x : ℂ) + t * I).im ≤ t
        rw [him]
      · show t ≤ ((x : ℂ) + t * I).im
        rw [him]
    have hmv := hconv.norm_image_sub_le_of_norm_deriv_le (f := χ.LFunction) (C := C₂ * ℓ ^ 2)
      (fun z _ => hdiff z)
      (fun z hz => hU2' z (le_antisymm hz.2.1 hz.2.2) hz.1)
      (hmem (1 + δ) (by linarith)) (hmem σ hσδ)
    have hnorm : ‖((σ : ℂ) + t * I) - (((1 + δ : ℝ) : ℂ) + t * I)‖ ≤ 2 * δ := by
      have e : ((σ : ℂ) + t * I) - (((1 + δ : ℝ) : ℂ) + t * I) = ((σ - (1 + δ) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hdiffb : ‖χ.LFunction (σ + t * I) - χ.LFunction (((1 + δ : ℝ) : ℂ) + t * I)‖
        ≤ C₂ * ℓ ^ 2 * (2 * δ) :=
      le_trans hmv (by gcongr)
    have h3 := norm_sub_norm_le (χ.LFunction (((1 + δ : ℝ) : ℂ) + t * I))
      (χ.LFunction (σ + t * I))
    rw [norm_sub_rev] at h3
    have hbd : C₂ * ℓ ^ 2 * (2 * δ) ≤ cZ * κ ^ 3 * (m / ℓ ^ 8) / 2 := by
      calc C₂ * ℓ ^ 2 * (2 * δ) = 2 * C₂ * (δ * ℓ ^ 2) := by ring
        _ = 2 * C₂ * κ * (κ ^ 3 * (m / ℓ ^ 8)) := by
            rw [hδℓ]
            ring
        _ ≤ cZ / 2 * (κ ^ 3 * (m / ℓ ^ 8)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            linarith
        _ = _ := by ring
    linarith

end BHB.SW
end
end Src_BHB_SW_ZeroFree

section Src_BHB_SW_RealChar

open Complex

noncomputable section

namespace BHB.SW

theorem norm_LFunction_ge_near_one : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ s : ℂ,
      ‖s - 1‖ ≤ c * ‖χ.LFunction 1‖ / Real.log (2 * q) ^ 2 →
        ‖χ.LFunction 1‖ / 2 ≤ ‖χ.LFunction s‖ := by
  obtain ⟨C₁, hC₁, hL1⟩ := norm_LFunction_one_le_log
  obtain ⟨C₂, hC₂, hU2⟩ := norm_deriv_LFunction_le
  obtain ⟨c, hc0, hc1, hcC₁, hcC₂⟩ :
      ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ c ≤ 1 / (8 * C₁) ∧ c ≤ 1 / (8 * C₂) :=
    ⟨min 1 (min (1 / (8 * C₁)) (1 / (8 * C₂))), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hcC₁' : c * C₁ ≤ 1 / 8 := by
    rw [le_div_iff₀ (by positivity)] at hcC₁
    linarith
  have hcC₂' : c * C₂ ≤ 1 / 8 := by
    rw [le_div_iff₀ (by positivity)] at hcC₂
    linarith
  refine ⟨c, hc0, hc1, fun q _ χ hχ s hs => ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hlq1 : 1 < Real.log (2 * q) := by
    have := one_lt_ell hχ 0
    rwa [ell_zero] at this
  have hΛ : ‖χ.LFunction 1‖ ≤ C₁ * Real.log (2 * q) := hL1 q χ hχ
  have hΛ0 : 0 ≤ ‖χ.LFunction 1‖ := norm_nonneg _
  have hdiff : Differentiable ℂ χ.LFunction := DirichletCharacter.differentiable_LFunction hχ

  have hell : ∀ z : ℂ, |z.im| ≤ 1 → ell q z.im ≤ 2 * Real.log (2 * q) := by
    intro z hz
    have h2 : 2 * Real.log (2 * (q : ℝ)) = Real.log ((2 * (q : ℝ)) ^ 2) := by
      rw [Real.log_pow]
      norm_num
    rw [h2]
    unfold ell
    apply Real.log_le_log (by positivity)
    nlinarith [abs_nonneg z.im]
  have h3 : ‖χ.LFunction 1‖ - ‖χ.LFunction s‖ ≤ ‖χ.LFunction s - χ.LFunction 1‖ := by
    rw [norm_sub_rev]
    exact norm_sub_norm_le _ _
  generalize Real.log (2 * q) = lq at *
  generalize ‖χ.LFunction 1‖ = Λ at *
  have hlq0 : 0 < lq := by linarith
  have plq : 0 < lq ^ 2 := by positivity
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = c * Λ / lq ^ 2 := ⟨_, rfl⟩
  rw [← hr] at hs
  have hr0 : 0 ≤ r := by
    rw [hr]
    positivity
  have hr8 : r ≤ 1 / (8 * lq) := by
    rw [hr, div_le_div_iff₀ plq (by positivity)]
    have h1 : c * Λ ≤ c * (C₁ * lq) := mul_le_mul_of_nonneg_left hΛ hc0.le
    have h2 : c * (C₁ * lq) * (8 * lq) ≤ 1 * lq ^ 2 := by
      have : c * (C₁ * lq) * (8 * lq) = 8 * (c * C₁) * lq ^ 2 := by ring
      rw [this]
      apply mul_le_mul_of_nonneg_right _ plq.le
      linarith
    calc c * Λ * (8 * lq) ≤ c * (C₁ * lq) * (8 * lq) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ 1 * lq ^ 2 := h2
  have hr1 : r ≤ 1 := by
    refine le_trans hr8 ?_
    rw [div_le_one (by positivity)]
    linarith

  have hball : ∀ z ∈ Metric.closedBall (1 : ℂ) r, ‖deriv χ.LFunction z‖ ≤ C₂ * (2 * lq) ^ 2 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have him : |z.im| ≤ r := by
      have h := Complex.abs_im_le_norm (z - 1)
      rw [sub_im, one_im, sub_zero] at h
      exact h.trans hz
    have hre : 1 - r ≤ z.re := by
      have h := Complex.abs_re_le_norm (z - 1)
      rw [sub_re, one_re] at h
      have h2 := abs_le.mp (h.trans hz)
      linarith [h2.1]
    have hℓz1 : 1 < ell q z.im := one_lt_ell hχ z.im
    have hℓz : ell q z.im ≤ 2 * lq := hell z (him.trans hr1)
    have hreg : 1 - 1 / (4 * ell q z.im) ≤ z.re := by
      have h1 : 1 / (8 * lq) ≤ 1 / (4 * ell q z.im) := by
        apply one_div_le_one_div_of_le (by positivity)
        linarith
      linarith
    calc ‖deriv χ.LFunction z‖ ≤ C₂ * ell q z.im ^ 2 := hU2 q χ hχ z hreg
      _ ≤ C₂ * (2 * lq) ^ 2 := by
          have : ell q z.im ^ 2 ≤ (2 * lq) ^ 2 := pow_le_pow_left₀ (by linarith) hℓz 2
          gcongr
  have hmv := (convex_closedBall (1 : ℂ) r).norm_image_sub_le_of_norm_deriv_le
    (f := χ.LFunction) (C := C₂ * (2 * lq) ^ 2) (fun z _ => hdiff z) hball
    (Metric.mem_closedBall_self hr0)
    (show s ∈ Metric.closedBall (1 : ℂ) r by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hs)
  have hsmall : ‖χ.LFunction s - χ.LFunction 1‖ ≤ Λ / 2 := by
    calc ‖χ.LFunction s - χ.LFunction 1‖ ≤ C₂ * (2 * lq) ^ 2 * ‖s - 1‖ := hmv
      _ ≤ C₂ * (2 * lq) ^ 2 * r := by gcongr
      _ = 4 * (c * C₂) * Λ := by
          rw [hr]
          field_simp
          ring
      _ ≤ 4 * (1 / 8) * Λ := by gcongr
      _ = Λ / 2 := by ring
  linarith

theorem norm_LFunction_ge_unified : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ η : ℝ, 0 < η → η ≤ 1 →
      (χ ^ 2 = 1 → η ≤ ‖χ.LFunction 1‖) → ∀ σ t : ℝ,
        1 - c * η / ell q t ^ 12 ≤ σ → σ ≤ 2 →
          c * η / ell q t ^ 10 ≤ ‖χ.LFunction (σ + t * I)‖ := by
  obtain ⟨c₀, hc₀, hZ0⟩ := norm_LFunction_ge_of_one_lt
  obtain ⟨c₂, hc₂, hc₂1, hZ2⟩ := norm_LFunction_ge_near_one_line
  obtain ⟨cR, hcR, hcR1, hR1⟩ := norm_LFunction_ge_near_one
  have hc : 0 < min (min (c₂ * cR / 2) (c₀ * cR / 2)) (cR / 2) :=
    lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hcA : min (min (c₂ * cR / 2) (c₀ * cR / 2)) (cR / 2) ≤ c₂ * cR / 2 :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have hcB : min (min (c₂ * cR / 2) (c₀ * cR / 2)) (cR / 2) ≤ c₀ * cR / 2 :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have hcC : min (min (c₂ * cR / 2) (c₀ * cR / 2)) (cR / 2) ≤ cR / 2 := min_le_right _ _
  generalize min (min (c₂ * cR / 2) (c₀ * cR / 2)) (cR / 2) = c at hc hcA hcB hcC
  refine ⟨c, hc, by linarith, ?_⟩
  intro q _ χ hχ η hη hη1 hreal σ t hσ hσ2
  have hℓ1 : 1 < ell q t := one_lt_ell hχ t
  have hlq1 : 1 < Real.log (2 * q) := by
    have := one_lt_ell hχ 0
    rwa [ell_zero] at this
  have hlq_le : Real.log (2 * q) ≤ ell q t := by
    have := ell_le_ell q (t := 0) (t' := t) (by simp)
    rwa [ell_zero] at this
  have hZ2' := hZ2 q χ hχ σ t
  have hZ0' := hZ0 q χ σ t
  have hR1' := hR1 q χ hχ ((σ : ℂ) + t * I)
  generalize ell q t = ℓ at *
  generalize Real.log (2 * q) = lq at *
  have hℓ0 : 0 < ℓ := by linarith
  have hlq0 : 0 < lq := by linarith
  have p2 : 0 < ℓ ^ 2 := by positivity
  have p8 : 0 < ℓ ^ 8 := by positivity
  have p10 : 0 < ℓ ^ 10 := by positivity
  have p12 : 0 < ℓ ^ 12 := by positivity
  have e12 : ℓ ^ 12 = ℓ ^ 2 * ℓ ^ 10 := by ring
  have e10 : ℓ ^ 10 = ℓ ^ 2 * ℓ ^ 8 := by ring
  have one2 : 1 ≤ ℓ ^ 2 := one_le_pow₀ hℓ1.le
  have one8 : 1 ≤ ℓ ^ 8 := one_le_pow₀ hℓ1.le
  have one10 : 1 ≤ ℓ ^ 10 := one_le_pow₀ hℓ1.le
  have hcη : 0 < c * η := by positivity
  by_cases hsq : χ ^ 2 = 1
  ·
    have hlam := hreal hsq
    have hlq2 : lq ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ hlq0.le hlq_le 2
    have plq : 0 < lq ^ 2 := by positivity
    have onelq : 1 ≤ lq ^ 2 := one_le_pow₀ hlq1.le
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = cR * η / lq ^ 2 := ⟨_, rfl⟩
    have hρ0 : 0 < ρ := by
      rw [hρ]
      positivity
    have hρ_ge : cR * η / ℓ ^ 2 ≤ ρ := by
      rw [hρ]
      exact div_le_div_of_nonneg_left (by positivity) plq hlq2
    have hρ1 : ρ ≤ 1 := by
      rw [hρ, div_le_one plq]
      nlinarith
    have hρr : ρ ≤ cR * ‖χ.LFunction 1‖ / lq ^ 2 := by
      rw [hρ]
      gcongr

    have hκ0 : 0 < cR * η / ℓ ^ 2 := by positivity
    have hA12 : c * η / ℓ ^ 12 ≤ c₂ * (cR * η / ℓ ^ 2 / 2) / ℓ ^ 10 := by
      rw [e12, div_le_div_iff₀ (by positivity) p10]
      have : c * η ≤ c₂ * cR / 2 * η := by gcongr
      have h3 : c₂ * (cR * η / ℓ ^ 2 / 2) * (ℓ ^ 2 * ℓ ^ 10) = c₂ * cR / 2 * η * ℓ ^ 10 := by
        field_simp
      rw [h3]
      nlinarith
    have hA10 : c * η / ℓ ^ 10 ≤ c₂ * (cR * η / ℓ ^ 2 / 2) / ℓ ^ 8 := by
      rw [e10, div_le_div_iff₀ (by positivity) p8]
      have : c * η ≤ c₂ * cR / 2 * η := by gcongr
      have h3 : c₂ * (cR * η / ℓ ^ 2 / 2) * (ℓ ^ 2 * ℓ ^ 8) = c₂ * cR / 2 * η * ℓ ^ 8 := by
        field_simp
      rw [h3]
      nlinarith
    by_cases ht : ρ / 2 ≤ |t|
    · have hm : mfac χ t = min |t| 1 := mfac_of_sq_eq_one hsq t
      have hm_ge : cR * η / ℓ ^ 2 / 2 ≤ mfac χ t := by
        rw [hm]
        exact le_min (by linarith) (by linarith)
      have hreg : 1 - c₂ * mfac χ t / ℓ ^ 10 ≤ σ := by
        have : c₂ * (cR * η / ℓ ^ 2 / 2) / ℓ ^ 10 ≤ c₂ * mfac χ t / ℓ ^ 10 := by gcongr
        linarith
      have h := hZ2' hreg hσ2
      calc c * η / ℓ ^ 10 ≤ c₂ * (cR * η / ℓ ^ 2 / 2) / ℓ ^ 8 := hA10
        _ ≤ c₂ * mfac χ t / ℓ ^ 8 := by gcongr
        _ ≤ _ := h
    · have ht' : |t| < ρ / 2 := not_le.mp ht
      have hsmall : c * η / ℓ ^ 12 ≤ ρ / 2 := by
        have h1 : c * η / ℓ ^ 12 ≤ c * η / ℓ ^ 2 :=
          div_le_div_of_nonneg_left hcη.le p2 (pow_le_pow_right₀ hℓ1.le (by norm_num))
        have h2 : c * η / ℓ ^ 2 ≤ cR / 2 * η / ℓ ^ 2 := by gcongr
        have h3 : cR / 2 * η / ℓ ^ 2 = cR * η / ℓ ^ 2 / 2 := by ring
        linarith
      by_cases hσ' : σ ≤ 1 + ρ / 2
      · have hnorm : ‖((σ : ℂ) + t * I) - 1‖ ≤ ρ := by
          have e : ((σ : ℂ) + t * I) - 1 = ((σ - 1 : ℝ) : ℂ) + ((t : ℝ) : ℂ) * I := by
            push_cast
            ring
          rw [e]
          calc ‖((σ - 1 : ℝ) : ℂ) + ((t : ℝ) : ℂ) * I‖
              ≤ ‖((σ - 1 : ℝ) : ℂ)‖ + ‖((t : ℝ) : ℂ) * I‖ := norm_add_le _ _
            _ = |σ - 1| + |t| := by
                rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
                  Real.norm_eq_abs, Real.norm_eq_abs]
            _ ≤ ρ / 2 + ρ / 2 := by
                apply add_le_add _ ht'.le
                rw [abs_le]
                constructor <;> linarith
            _ = ρ := by ring
        have h := hR1' (le_trans hnorm hρr)
        have hc12 : c ≤ 1 / 2 := by linarith
        calc c * η / ℓ ^ 10 ≤ c * η := div_le_self hcη.le one10
          _ ≤ η / 2 := by nlinarith
          _ ≤ ‖χ.LFunction 1‖ / 2 := by linarith
          _ ≤ _ := h
      · have hσ'' : 1 + ρ / 2 < σ := not_le.mp hσ'
        have h := hZ0' (by linarith) hσ2
        have h1 : c * η / ℓ ^ 10 ≤ c * η / ℓ ^ 2 :=
          div_le_div_of_nonneg_left hcη.le p2 (pow_le_pow_right₀ hℓ1.le (by norm_num))
        have h2 : c * η / ℓ ^ 2 ≤ c₀ * cR / 2 * η / ℓ ^ 2 := by gcongr
        have h3 : c₀ * cR / 2 * η / ℓ ^ 2 = c₀ * (cR * η / ℓ ^ 2 / 2) := by ring
        have h4 : c₀ * (cR * η / ℓ ^ 2 / 2) ≤ c₀ * (σ - 1) := by
          apply mul_le_mul_of_nonneg_left _ hc₀.le
          linarith
        linarith
  ·
    have hm : mfac χ t = 1 := mfac_of_sq_ne_one hsq t
    rw [hm] at hZ2'
    have hcc₂ : c * η ≤ c₂ * 1 := by
      have h1 : c₂ * cR ≤ c₂ * 1 := mul_le_mul_of_nonneg_left hcR1 hc₂.le
      have h3 : c * η ≤ c * 1 := mul_le_mul_of_nonneg_left hη1 hc.le
      linarith
    have hreg : 1 - c₂ * 1 / ℓ ^ 10 ≤ σ := by
      have h1 : c * η / ℓ ^ 12 ≤ c * η / ℓ ^ 10 :=
        div_le_div_of_nonneg_left hcη.le p10 (pow_le_pow_right₀ hℓ1.le (by norm_num))
      have h2 : c * η / ℓ ^ 10 ≤ c₂ * 1 / ℓ ^ 10 := by gcongr
      linarith
    have h := hZ2' hreg hσ2
    have h1 : c * η / ℓ ^ 10 ≤ c * η / ℓ ^ 8 :=
      div_le_div_of_nonneg_left hcη.le p8 (pow_le_pow_right₀ hℓ1.le (by norm_num))
    have h2 : c * η / ℓ ^ 8 ≤ c₂ * 1 / ℓ ^ 8 := by gcongr
    linarith

theorem logDeriv_LFunction_bound : ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ η : ℝ, 0 < η → η ≤ 1 →
      (χ ^ 2 = 1 → η ≤ ‖χ.LFunction 1‖) → ∀ s : ℂ,
        1 - c * η / ell q s.im ^ 12 ≤ s.re → s.re ≤ 2 →
          χ.LFunction s ≠ 0 ∧
            ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ C * ell q s.im ^ 12 / η := by
  obtain ⟨c, hc, hc1, h2⟩ := norm_LFunction_ge_unified
  obtain ⟨C₂, hC₂, hU2⟩ := norm_deriv_LFunction_le
  refine ⟨c / 4, C₂ / c, by positivity, by linarith, by positivity, ?_⟩
  intro q _ χ hχ η hη hη1 hreal s hs hs2
  have hℓ : 1 < ell q s.im := one_lt_ell hχ s.im
  set ℓ := ell q s.im with hℓdef
  have hℓ0 : 0 < ℓ := by linarith
  have h12 : 0 < ℓ ^ 12 := by positivity
  have hreg : 1 - c * η / ℓ ^ 12 ≤ s.re := by
    have : c / 4 * η / ℓ ^ 12 ≤ c * η / ℓ ^ 12 := by gcongr; linarith
    linarith
  have hlow := h2 q χ hχ η hη hη1 hreal s.re s.im hreg hs2
  rw [Complex.re_add_im] at hlow
  have hpos : 0 < c * η / ℓ ^ 10 := by positivity
  have hne : χ.LFunction s ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hlow
    linarith
  refine ⟨hne, ?_⟩
  have hreg2 : 1 - 1 / (4 * ℓ) ≤ s.re := by
    have : c / 4 * η / ℓ ^ 12 ≤ 1 / (4 * ℓ) := by
      rw [div_le_div_iff₀ h12 (by positivity)]
      have h1 : ℓ ≤ ℓ ^ 12 := by
        calc ℓ = ℓ ^ 1 := (pow_one ℓ).symm
          _ ≤ ℓ ^ 12 := pow_le_pow_right₀ hℓ.le (by norm_num)
      have h3 : c * η ≤ 1 := by nlinarith
      nlinarith
    linarith
  have hd := hU2 q χ hχ s hreg2
  rw [norm_div]
  calc ‖deriv χ.LFunction s‖ / ‖χ.LFunction s‖ ≤ (C₂ * ℓ ^ 2) / (c * η / ℓ ^ 10) := by
        gcongr
    _ = C₂ / c * ℓ ^ 12 / η := by
        field_simp

end BHB.SW
end
end Src_BHB_SW_RealChar

section Src_BHB_SW_SiegelCoeff

open Complex
open ArithmeticFunction (vonMangoldt)
open scoped ComplexOrder

noncomputable section

namespace BHB.SW

variable {q₁ q₂ : ℕ}

def logMul (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => (Real.log n : ℂ) * f n, by simp⟩

def vonMul (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => (vonMangoldt n : ℂ) * f n, by simp⟩

theorem logMul_apply (f : ArithmeticFunction ℂ) (n : ℕ) :
    logMul f n = (Real.log n : ℂ) * f n := rfl

theorem vonMul_apply (f : ArithmeticFunction ℂ) (n : ℕ) :
    vonMul f n = (vonMangoldt n : ℂ) * f n := rfl

theorem logMul_mul (f g : ArithmeticFunction ℂ) :
    logMul (f * g) = logMul f * g + f * logMul g := by
  ext n
  simp only [logMul_apply, ArithmeticFunction.mul_apply, ArithmeticFunction.add_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hmul, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  have h1 : (x.1 : ℝ) ≠ 0 := by
    exact_mod_cast left_ne_zero_of_mul (hmul ▸ hn)
  have h2 : (x.2 : ℝ) ≠ 0 := by
    exact_mod_cast right_ne_zero_of_mul (hmul ▸ hn)
  rw [← hmul, Nat.cast_mul, Real.log_mul h1 h2, ofReal_add]
  ring

theorem logMul_of_completelyMultiplicative {c : ArithmeticFunction ℂ}
    (hc : ∀ m n, c (m * n) = c m * c n) : logMul c = vonMul c * c := by
  ext n
  rw [logMul_apply, ArithmeticFunction.mul_apply]
  have key : ∀ x ∈ n.divisorsAntidiagonal,
      vonMul c x.1 * c x.2 = (vonMangoldt x.1 : ℂ) * c n := by
    intro x hx
    obtain ⟨hmul, -⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    rw [vonMul_apply, mul_assoc, ← hc, hmul]
  rw [Finset.sum_congr rfl key, ← Finset.sum_mul,
    Nat.sum_divisorsAntidiagonal (f := fun d _ => (vonMangoldt d : ℂ)), ← ofReal_sum,
    ArithmeticFunction.vonMangoldt_sum]

theorem zeta_mul_apply (m n : ℕ) :
    ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) (m * n) =
      ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) m *
        ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hm, hn]

theorem toArithmeticFunction_char_mul_apply {q : ℕ} (χ : DirichletCharacter ℂ q) (m n : ℕ) :
    toArithmeticFunction (fun k : ℕ => χ k) (m * n) =
      toArithmeticFunction (fun k : ℕ => χ k) m * toArithmeticFunction (fun k : ℕ => χ k) n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  simp [toArithmeticFunction, hm, hn]

theorem prodChar_apply_nat [NeZero q₁] [NeZero q₂] (χ₁ : DirichletCharacter ℂ q₁)
    (χ₂ : DirichletCharacter ℂ q₂) (n : ℕ) : prodChar χ₁ χ₂ n = χ₁ n * χ₂ n := by
  unfold prodChar
  by_cases hn : n.Coprime (q₁ * q₂)
  · have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₁ (Dvd.intro q₂ rfl) (a := (n : ℤ))
      (Nat.isCoprime_iff_coprime.mpr hn)
    have h2 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₂ (Dvd.intro_left q₁ rfl)
      (a := (n : ℤ)) (Nat.isCoprime_iff_coprime.mpr hn)
    rw [Int.cast_natCast, Int.cast_natCast] at h1 h2
    rw [MulChar.mul_apply, h1, h2]
  · have hnu : ¬ IsUnit ((n : ℕ) : ZMod (q₁ * q₂)) := by rwa [ZMod.isUnit_iff_coprime]
    rw [MulChar.map_nonunit _ hnu]
    have hor : ¬ n.Coprime q₁ ∨ ¬ n.Coprime q₂ := by
      by_contra h
      rw [not_or, not_not, not_not] at h
      exact hn (Nat.Coprime.mul_right h.1 h.2)
    rcases hor with h | h
    · rw [MulChar.map_nonunit χ₁ (by rwa [ZMod.isUnit_iff_coprime]), zero_mul]
    · rw [MulChar.map_nonunit χ₂ (by rwa [ZMod.isUnit_iff_coprime]), mul_zero]

theorem siegelCoeff_one (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂) :
    siegelCoeff χ₁ χ₂ 1 = 1 := by
  unfold siegelCoeff
  exact (χ₁.isMultiplicative_zetaMul.mul
    ((DirichletCharacter.isMultiplicative_toArithmeticFunction χ₂).mul
      (DirichletCharacter.isMultiplicative_toArithmeticFunction (prodChar χ₁ χ₂)))).map_one

theorem logMul_siegelCoeff (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂) :
    logMul (siegelCoeff χ₁ χ₂) =
      (vonMul ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) +
        vonMul (toArithmeticFunction (fun n : ℕ => χ₁ n)) +
        vonMul (toArithmeticFunction (fun n : ℕ => χ₂ n)) +
        vonMul (toArithmeticFunction (fun n : ℕ => prodChar χ₁ χ₂ n))) * siegelCoeff χ₁ χ₂ := by
  unfold siegelCoeff DirichletCharacter.zetaMul
  rw [logMul_mul, logMul_mul, logMul_mul,
    logMul_of_completelyMultiplicative zeta_mul_apply,
    logMul_of_completelyMultiplicative (toArithmeticFunction_char_mul_apply χ₁),
    logMul_of_completelyMultiplicative (toArithmeticFunction_char_mul_apply χ₂),
    logMul_of_completelyMultiplicative (toArithmeticFunction_char_mul_apply (prodChar χ₁ χ₂))]
  ring

theorem log_mul_siegelCoeff [NeZero q₁] [NeZero q₂] (χ₁ : DirichletCharacter ℂ q₁)
    (χ₂ : DirichletCharacter ℂ q₂) (n : ℕ) :
    (Real.log n : ℂ) * siegelCoeff χ₁ χ₂ n =
      ∑ d ∈ n.divisorsAntidiagonal,
        (vonMangoldt d.1 : ℂ) * ((1 + χ₁ d.1) * (1 + χ₂ d.1)) * siegelCoeff χ₁ χ₂ d.2 := by
  rw [← logMul_apply, logMul_siegelCoeff, ArithmeticFunction.mul_apply]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hmul, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  have h1 : x.1 ≠ 0 := left_ne_zero_of_mul (hmul ▸ hn)
  congr 1
  rw [ArithmeticFunction.add_apply, ArithmeticFunction.add_apply, ArithmeticFunction.add_apply,
    vonMul_apply, vonMul_apply, vonMul_apply, vonMul_apply,
    ← χ₁.apply_eq_toArithmeticFunction_apply h1, ← χ₂.apply_eq_toArithmeticFunction_apply h1,
    ← (prodChar χ₁ χ₂).apply_eq_toArithmeticFunction_apply h1, prodChar_apply_nat,
    ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne h1, Nat.cast_one]
  ring

theorem siegelCoeff_nonneg [NeZero q₁] [NeZero q₂] {χ₁ : DirichletCharacter ℂ q₁}
    {χ₂ : DirichletCharacter ℂ q₂} (h₁ : χ₁ ^ 2 = 1) (h₂ : χ₂ ^ 2 = 1) (n : ℕ) :
    0 ≤ siegelCoeff χ₁ χ₂ n := by

  have hquad : ∀ {q : ℕ} {χ : DirichletCharacter ℂ q}, χ ^ 2 = 1 → ∀ d : ℕ, (0 : ℂ) ≤ 1 + χ d := by
    intro q χ hχ d
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ (d : ZMod q) with h | h | h <;> rw [h]
    · simp
    · norm_num
    · simp
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with hlt | hge
    · interval_cases n
      · simp
      · rw [siegelCoeff_one]
        exact zero_le_one
    · have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hge)
      have hrec := log_mul_siegelCoeff χ₁ χ₂ n
      have hsum : 0 ≤ ∑ d ∈ n.divisorsAntidiagonal,
          (vonMangoldt d.1 : ℂ) * ((1 + χ₁ d.1) * (1 + χ₂ d.1)) * siegelCoeff χ₁ χ₂ d.2 := by
        refine Finset.sum_nonneg fun x hx => ?_
        obtain ⟨hmul, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hx
        have hΛ : (0 : ℂ) ≤ (vonMangoldt x.1 : ℂ) :=
          zero_le_real.mpr ArithmeticFunction.vonMangoldt_nonneg
        have hle : x.2 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Dvd.intro_left _ hmul)
        rcases hle.lt_or_eq with hlt' | heq
        · exact mul_nonneg (mul_nonneg hΛ (mul_nonneg (hquad h₁ _) (hquad h₂ _))) (ih _ hlt')
        · have hx1 : x.1 = 1 := by
            have : x.1 * n = 1 * n := by rw [one_mul, ← heq]; exact heq ▸ hmul
            exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hn) this
          rw [hx1, ArithmeticFunction.vonMangoldt_apply_one]
          simp
      have heq : siegelCoeff χ₁ χ₂ n = (((Real.log n)⁻¹ : ℝ) : ℂ) *
          ∑ d ∈ n.divisorsAntidiagonal,
            (vonMangoldt d.1 : ℂ) * ((1 + χ₁ d.1) * (1 + χ₂ d.1)) * siegelCoeff χ₁ χ₂ d.2 := by
        rw [← hrec, ← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ hlog.ne', ofReal_one, one_mul]
      rw [heq]
      exact mul_nonneg (zero_le_real.mpr (inv_pos.mpr hlog).le) hsum

theorem LSeriesSummable_siegelCoeff (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (fun n => siegelCoeff χ₁ χ₂ n) s := by
  have hchar : ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
      LSeriesSummable (fun n => toArithmeticFunction (fun k : ℕ => χ k) n) s := by
    intro q χ
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n hn => ?_) hs
    simpa only [toArithmeticFunction, ArithmeticFunction.coe_mk, hn, ↓reduceIte]
      using DirichletCharacter.norm_le_one χ _
  unfold siegelCoeff
  exact ArithmeticFunction.LSeriesSummable_mul (χ₁.LSeriesSummable_zetaMul hs)
    (ArithmeticFunction.LSeriesSummable_mul (hchar χ₂) (hchar (prodChar χ₁ χ₂)))

theorem LSeries_siegelCoeff [NeZero q₁] [NeZero q₂] (χ₁ : DirichletCharacter ℂ q₁)
    (χ₂ : DirichletCharacter ℂ q₂) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => siegelCoeff χ₁ χ₂ n) s = siegelF χ₁ χ₂ s := by
  have hsum : ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
      LSeriesSummable (fun n => toArithmeticFunction (fun k : ℕ => χ k) n) s := by
    intro q χ
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n hn => ?_) hs
    simpa only [toArithmeticFunction, ArithmeticFunction.coe_mk, hn, ↓reduceIte]
      using DirichletCharacter.norm_le_one χ _
  have hL : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      LSeries (fun n => toArithmeticFunction (fun k : ℕ => χ k) n) s = χ.LFunction s := by
    intro q _ χ
    rw [χ.LFunction_eq_LSeries hs]
    exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm
  have hζ : LSeriesSummable
      (fun n => ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) n) s :=
    ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs
  have hζL : LSeries
      (fun n => ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) n) s =
        riemannZeta s := by
    simp_rw [ArithmeticFunction.natCoe_apply]
    exact ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs
  unfold siegelCoeff siegelF DirichletCharacter.zetaMul
  rw [ArithmeticFunction.LSeries_mul' (ArithmeticFunction.LSeriesSummable_mul hζ (hsum χ₁))
      (ArithmeticFunction.LSeriesSummable_mul (hsum χ₂) (hsum (prodChar χ₁ χ₂))),
    ArithmeticFunction.LSeries_mul' hζ (hsum χ₁),
    ArithmeticFunction.LSeries_mul' (hsum χ₂) (hsum (prodChar χ₁ χ₂)),
    hL χ₁, hL χ₂, hL (prodChar χ₁ χ₂), hζL]
  ring

theorem abscissa_siegelCoeff_le (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂) :
    LSeries.abscissaOfAbsConv (fun n => siegelCoeff χ₁ χ₂ n) ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    fun _ hy => LSeriesSummable_siegelCoeff χ₁ χ₂ (by simpa using hy)

end BHB.SW
end
end Src_BHB_SW_SiegelCoeff

section Src_BHB_SW_SiegelEstermann

open Complex

noncomputable section

namespace BHB.SW

variable {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]

theorem differentiable_zetaTimes : Differentiable ℂ zetaTimes := by
  have h := DirichletCharacter.differentiable_LFunctionTrivChar₁ 1
  have e : DirichletCharacter.LFunctionTrivChar₁ 1 = zetaTimes := by
    unfold DirichletCharacter.LFunctionTrivChar₁ zetaTimes DirichletCharacter.LFunctionTrivChar
    simp [DirichletCharacter.LFunction_modOne_eq]
  rwa [e] at h

theorem differentiable_siegelH {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (h₁ : χ₁ ≠ 1) (h₂ : χ₂ ≠ 1) (h₁₂ : prodChar χ₁ χ₂ ≠ 1) :
    Differentiable ℂ (siegelH χ₁ χ₂) := by
  unfold siegelH
  exact ((differentiable_zetaTimes.mul (DirichletCharacter.differentiable_LFunction h₁)).mul
    (DirichletCharacter.differentiable_LFunction h₂)).mul
    (DirichletCharacter.differentiable_LFunction h₁₂)

theorem differentiable_siegelG {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (h₁ : χ₁ ≠ 1) (h₂ : χ₂ ≠ 1) (h₁₂ : prodChar χ₁ χ₂ ≠ 1) :
    Differentiable ℂ (siegelG χ₁ χ₂) := by
  rw [← differentiableOn_univ]
  unfold siegelG
  exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr
    (differentiable_siegelH h₁ h₂ h₁₂).differentiableOn

theorem siegelG_of_ne_one (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂) {s : ℂ}
    (hs : s ≠ 1) : siegelG χ₁ χ₂ s = siegelF χ₁ χ₂ s - siegelLam χ₁ χ₂ / (s - 1) := by
  have hs' : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  rw [siegelG, dslope_of_ne _ hs, slope, siegelH_one, siegelH_of_ne_one χ₁ χ₂ hs, vsub_eq_sub,
    smul_eq_mul]
  field_simp

theorem norm_LFunction_le_seven_mul {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {s : ℂ} (hs : s ∈ Metric.closedBall (2 : ℂ) (3 / 2)) : ‖χ.LFunction s‖ ≤ 7 * q := by
  rw [mem_closedBall_iff_norm] at hs
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hre : 1 / 2 ≤ s.re := by
    have h1 := Complex.abs_re_le_norm (s - 2)
    have h2 : (s - 2).re = s.re - 2 := by simp
    rw [h2] at h1
    have := (abs_le.mp (h1.trans hs)).1
    linarith
  have hn : ‖s‖ ≤ 7 / 2 := by
    have h1 : ‖s‖ ≤ ‖s - 2‖ + ‖(2 : ℂ)‖ := by
      simpa using norm_add_le (s - 2) 2
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    linarith
  have hpos : 0 < s.re := by linarith
  refine (BHB.LFacts.norm_LFunction_le_of_re_pos hχ hpos).trans ?_
  rw [div_le_iff₀ hpos]
  nlinarith [norm_nonneg s]

theorem norm_siegelH_le : ∃ C : ℝ, 0 < C ∧ ∀ (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂),
    χ₁ ≠ 1 → χ₂ ≠ 1 → prodChar χ₁ χ₂ ≠ 1 → ∀ s ∈ Metric.closedBall (2 : ℂ) (3 / 2),
      ‖siegelH χ₁ χ₂ s‖ ≤ C * ((q₁ : ℝ) * q₂) ^ 2 := by
  obtain ⟨CZ, hCZ⟩ := (isCompact_closedBall (2 : ℂ) (3 / 2)).exists_bound_of_continuousOn
    differentiable_zetaTimes.continuous.continuousOn
  refine ⟨343 * max CZ 1, by positivity, fun q₁ q₂ _ _ χ₁ χ₂ h₁ h₂ h₁₂ s hs => ?_⟩
  have hq₁ : (0 : ℝ) < q₁ := by exact_mod_cast NeZero.pos q₁
  have hq₂ : (0 : ℝ) < q₂ := by exact_mod_cast NeZero.pos q₂
  have hZ : ‖zetaTimes s‖ ≤ max CZ 1 := (hCZ s hs).trans (le_max_left _ _)
  have hL₁ := norm_LFunction_le_seven_mul h₁ hs
  have hL₂ := norm_LFunction_le_seven_mul h₂ hs
  have hL₁₂ := norm_LFunction_le_seven_mul h₁₂ hs
  rw [Nat.cast_mul] at hL₁₂
  unfold siegelH
  rw [norm_mul, norm_mul, norm_mul]
  calc ‖zetaTimes s‖ * ‖χ₁.LFunction s‖ * ‖χ₂.LFunction s‖ * ‖(prodChar χ₁ χ₂).LFunction s‖
      ≤ max CZ 1 * (7 * q₁) * (7 * q₂) * (7 * ((q₁ : ℝ) * q₂)) := by gcongr
    _ = 343 * max CZ 1 * ((q₁ : ℝ) * q₂) ^ 2 := by ring

theorem norm_siegelG_le : ∃ C : ℝ, 0 < C ∧ ∀ (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂),
    χ₁ ≠ 1 → χ₂ ≠ 1 → prodChar χ₁ χ₂ ≠ 1 → ∀ s ∈ Metric.sphere (2 : ℂ) (3 / 2),
      ‖siegelG χ₁ χ₂ s‖ ≤ C * ((q₁ : ℝ) * q₂) ^ 2 := by
  obtain ⟨C, hC, hH⟩ := norm_siegelH_le
  refine ⟨4 * C, by positivity, fun q₁ q₂ _ _ χ₁ χ₂ h₁ h₂ h₁₂ s hs => ?_⟩
  have hs' : ‖s - 2‖ = 3 / 2 := mem_sphere_iff_norm.mp hs
  have hHs := hH q₁ q₂ χ₁ χ₂ h₁ h₂ h₁₂ s (Metric.sphere_subset_closedBall hs)
  have hH1 := hH q₁ q₂ χ₁ χ₂ h₁ h₂ h₁₂ 1 (by
    rw [mem_closedBall_iff_norm]
    have : ‖(1 : ℂ) - 2‖ = 1 := by norm_num
    rw [this]; norm_num)
  have hsub : 1 / 2 ≤ ‖s - 1‖ := by
    have h1 : ‖s - 2‖ ≤ ‖s - 1‖ + ‖(1 : ℂ)‖ := by
      have := norm_sub_le (s - 1) 1
      rwa [show s - 1 - 1 = s - 2 by ring] at this
    rw [hs', norm_one] at h1
    linarith
  have hne : s ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hsub
    linarith
  rw [siegelG, dslope_of_ne _ hne, slope, vsub_eq_sub, norm_smul, norm_inv]
  have hpos : 0 < ‖s - 1‖ := by linarith
  rw [inv_mul_le_iff₀ hpos]
  have hQ : 0 ≤ C * ((q₁ : ℝ) * q₂) ^ 2 := by positivity
  calc ‖siegelH χ₁ χ₂ s - siegelH χ₁ χ₂ 1‖ ≤ ‖siegelH χ₁ χ₂ s‖ + ‖siegelH χ₁ χ₂ 1‖ := norm_sub_le _ _
    _ ≤ C * ((q₁ : ℝ) * q₂) ^ 2 + C * ((q₁ : ℝ) * q₂) ^ 2 := add_le_add hHs hH1
    _ ≤ ‖s - 1‖ * (4 * C * ((q₁ : ℝ) * q₂) ^ 2) := by nlinarith

open scoped ComplexOrder in

theorem iteratedDeriv_siegelF_two {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (h₁ : χ₁ ^ 2 = 1) (h₂ : χ₂ ^ 2 = 1) :
    ∃ b : ℕ → ℝ, (∀ m, 0 ≤ b m) ∧ 1 ≤ b 0 ∧
      ∀ m : ℕ, iteratedDeriv m (siegelF χ₁ χ₂) 2 = (-1) ^ m * (m.factorial : ℂ) * (b m : ℂ) := by
  set a : ℕ → ℂ := fun n => siegelCoeff χ₁ χ₂ n with ha
  have ha0 : 0 ≤ a := fun n => siegelCoeff_nonneg h₁ h₂ n
  have habs : LSeries.abscissaOfAbsConv a < ((2 : ℝ) : EReal) :=
    lt_of_le_of_lt (abscissa_siegelCoeff_le χ₁ χ₂) (by norm_cast)
  have halt : ∀ m, 0 ≤ (-1) ^ m * iteratedDeriv m (LSeries a) ((2 : ℝ) : ℂ) :=
    fun m => LSeries.iteratedDeriv_alternating ha0 habs m
  have hopen : IsOpen {s : ℂ | 1 < s.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
  have heq : Set.EqOn (siegelF χ₁ χ₂) (LSeries a) {s : ℂ | 1 < s.re} :=
    fun s hs => (LSeries_siegelCoeff χ₁ χ₂ hs).symm
  have h2mem : ((2 : ℝ) : ℂ) ∈ {s : ℂ | 1 < s.re} := by
    simp
  have hid : ∀ m, iteratedDeriv m (siegelF χ₁ χ₂) 2
      = iteratedDeriv m (LSeries a) ((2 : ℝ) : ℂ) := fun m => by
    have := heq.iteratedDeriv_of_isOpen hopen m h2mem
    simpa using this
  refine ⟨fun m => ((-1) ^ m * iteratedDeriv m (LSeries a) ((2 : ℝ) : ℂ)).re / m.factorial,
    fun m => ?_, ?_, fun m => ?_⟩
  · have := (Complex.nonneg_iff.mp (halt m)).1
    positivity
  · have hsum : LSeriesSummable a ((2 : ℝ) : ℂ) :=
      LSeriesSummable_siegelCoeff χ₁ χ₂ (by simp)
    have hle : LSeries.term a ((2 : ℝ) : ℂ) 1 ≤ LSeries a ((2 : ℝ) : ℂ) :=
      le_hasSum hsum.LSeriesHasSum 1 (fun j _ => LSeries.term_nonneg (ha0 j) 2)
    have h1 : LSeries.term a ((2 : ℝ) : ℂ) 1 = 1 := by
      rw [LSeries.term_of_ne_zero one_ne_zero]
      simp [ha, siegelCoeff_one]
    rw [h1] at hle
    have hre := (Complex.le_def.mp hle).1
    simpa using hre
  · rw [hid m]
    beta_reduce
    have him := (Complex.nonneg_iff.mp (halt m)).2
    set z := (-1) ^ m * iteratedDeriv m (LSeries a) ((2 : ℝ) : ℂ) with hz
    have hz' : (z.re : ℂ) = z := by
      apply Complex.ext
      · simp
      · simpa using him
    have hmz : iteratedDeriv m (LSeries a) ((2 : ℝ) : ℂ) = (-1) ^ m * z := by
      rw [hz, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨m, rfl⟩, one_mul]
    have hfac : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    rw [hmz, ofReal_div, hz', ofReal_natCast]
    field_simp

theorem iteratedDeriv_const_div_sub_one (c : ℂ) (m : ℕ) :
    iteratedDeriv m (fun s : ℂ => c / (s - 1)) 2 = (-1) ^ m * (m.factorial : ℂ) * c := by
  have h1 : (fun s : ℂ => c / (s - 1)) = fun s : ℂ => c * (fun z : ℂ => Inv.inv (z - 1)) s := by
    funext s
    rw [div_eq_mul_inv]
  rw [h1, iteratedDeriv_const_mul_field, iteratedDeriv_comp_sub_const, iteratedDeriv_eq_iterate]
  beta_reduce
  rw [iter_deriv_inv]
  norm_num
  ring

theorem iteratedDeriv_siegelG_two {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (h₁ : χ₁ ≠ 1) (h₂ : χ₂ ≠ 1) (h₁₂ : prodChar χ₁ χ₂ ≠ 1) {b : ℕ → ℝ}
    (hb : ∀ m : ℕ, iteratedDeriv m (siegelF χ₁ χ₂) 2 = (-1) ^ m * (m.factorial : ℂ) * (b m : ℂ))
    (m : ℕ) :
    iteratedDeriv m (siegelG χ₁ χ₂) 2
      = (-1) ^ m * (m.factorial : ℂ) * ((b m : ℂ) - siegelLam χ₁ χ₂) := by
  have hGd := differentiable_siegelG h₁ h₂ h₁₂
  have hopen : IsOpen {s : ℂ | s ≠ 1} := isOpen_ne
  have heq : Set.EqOn (siegelF χ₁ χ₂)
      (siegelG χ₁ χ₂ + fun s : ℂ => siegelLam χ₁ χ₂ / (s - 1)) {s : ℂ | s ≠ 1} := by
    intro s hs
    rw [Pi.add_apply, siegelG_of_ne_one χ₁ χ₂ hs]
    ring
  have h2 : (2 : ℂ) ∈ {s : ℂ | s ≠ 1} := by
    show (2 : ℂ) ≠ 1
    norm_num
  have hF := heq.iteratedDeriv_of_isOpen hopen m h2
  have hc1 : ContDiffAt ℂ m (siegelG χ₁ χ₂) 2 := hGd.contDiff.contDiffAt
  have hc2 : ContDiffAt ℂ m (fun s : ℂ => siegelLam χ₁ χ₂ / (s - 1)) 2 :=
    contDiffAt_const.div (contDiffAt_id.sub contDiffAt_const) (by norm_num)
  rw [iteratedDeriv_add hc1 hc2, iteratedDeriv_const_div_sub_one, hb m] at hF
  linear_combination -hF

theorem siegel_series : ∃ C : ℝ, 0 < C ∧ ∀ (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂),
    χ₁ ≠ 1 → χ₂ ≠ 1 → χ₁ ^ 2 = 1 → χ₂ ^ 2 = 1 → prodChar χ₁ χ₂ ≠ 1 →
    ∃ b : ℕ → ℝ, (∀ m, 0 ≤ b m) ∧ 1 ≤ b 0 ∧
      (∀ m : ℕ, ‖(b m : ℂ) - siegelLam χ₁ χ₂‖ ≤ C * ((q₁ : ℝ) * q₂) ^ 2 * (2 / 3) ^ m) ∧
      ∀ β : ℝ, β < 1 →
        HasSum (fun m : ℕ => ((b m : ℂ) - siegelLam χ₁ χ₂) * ((2 - β : ℝ) : ℂ) ^ m)
          (siegelF χ₁ χ₂ β - siegelLam χ₁ χ₂ / ((β : ℂ) - 1)) := by
  obtain ⟨C, hC, hG⟩ := norm_siegelG_le
  refine ⟨C, hC, fun q₁ q₂ _ _ χ₁ χ₂ h₁ h₂ hs₁ hs₂ h₁₂ => ?_⟩
  obtain ⟨b, hb, hb0, hbF⟩ := iteratedDeriv_siegelF_two hs₁ hs₂
  have hGd := differentiable_siegelG h₁ h₂ h₁₂
  have hder := iteratedDeriv_siegelG_two h₁ h₂ h₁₂ hbF
  refine ⟨b, hb, hb0, fun m => ?_, fun β hβ => ?_⟩
  · have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m
      (by norm_num : (0 : ℝ) < 3 / 2) (hGd.diffContOnCl (s := Metric.ball (2 : ℂ) (3 / 2)))
      (hG q₁ q₂ χ₁ χ₂ h₁ h₂ h₁₂)
    rw [hder m, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast] at hcauchy
    have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    have h3 : ((m.factorial : ℝ) * (C * ((q₁ : ℝ) * q₂) ^ 2) / (3 / 2) ^ m)
        = m.factorial * (C * ((q₁ : ℝ) * q₂) ^ 2 * (2 / 3) ^ m) := by
      rw [show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num, inv_pow]
      field_simp
    rw [h3] at hcauchy
    exact le_of_mul_le_mul_left hcauchy hfac
  · have hβne : (β : ℂ) ≠ 1 := by
      intro h
      have : β = 1 := by exact_mod_cast h
      linarith
    have hT := Complex.hasSum_taylorSeries_of_entire hGd 2 (β : ℂ)
    rw [siegelG_of_ne_one χ₁ χ₂ hβne] at hT
    have hfun : (fun n : ℕ => ((n.factorial : ℂ))⁻¹ • ((β : ℂ) - 2) ^ n •
          iteratedDeriv n (siegelG χ₁ χ₂) 2)
        = fun m : ℕ => ((b m : ℂ) - siegelLam χ₁ χ₂) * ((2 - β : ℝ) : ℂ) ^ m := by
      funext n
      have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      have hpow : ((2 - β : ℝ) : ℂ) ^ n = ((β : ℂ) - 2) ^ n * (-1) ^ n := by
        rw [← mul_pow]
        push_cast
        ring
      rw [hder n, smul_eq_mul, smul_eq_mul, hpow]
      field_simp
    rw [hfun] at hT
    exact hT

theorem estermann_real_core (C : ℝ) (hC : 1 ≤ C) : ∃ K : ℝ, 0 < K ∧
    ∀ (Q : ℝ) (lam : ℂ) (b : ℕ → ℝ) (β : ℝ) (S : ℂ), 1 ≤ Q → (∀ m, 0 ≤ b m) → 1 ≤ b 0 →
      (∀ m : ℕ, ‖(b m : ℂ) - lam‖ ≤ C * Q ^ 2 * (2 / 3) ^ m) → 7 / 8 ≤ β → β < 1 →
      HasSum (fun m : ℕ => ((b m : ℂ) - lam) * ((2 - β : ℝ) : ℂ) ^ m) S →
        1 / 2 - K * ‖lam‖ * Q ^ (8 * (1 - β)) / (1 - β) ≤ S.re - lam.re / (1 - β) := by
  refine ⟨Real.exp (1 / 4) * (8 * C), by positivity, ?_⟩
  intro Q lam b β S hQ hb hb0 hbd hβ hβ1 hS
  have hQ0 : 0 < Q := by linarith
  have hδ : 0 < 1 - β := by linarith
  have hδ8 : 1 - β ≤ 1 / 8 := by linarith
  set y : ℝ := 2 - β with hy
  have hy1 : 1 < y := by rw [hy]; linarith
  have hy0 : 0 < y := by linarith
  have hy98 : y ≤ 9 / 8 := by rw [hy]; linarith
  set D : ℝ := C * Q ^ 2 with hD
  have hD1 : 1 ≤ D := by
    have : 1 ≤ Q ^ 2 := one_le_pow₀ hQ
    exact one_le_mul_of_one_le_of_one_le hC this

  set L : ℝ := Real.log (8 * D) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  set M : ℕ := ⌈4 * L⌉₊ + 1 with hM
  have hM_lb : 4 * L ≤ M := by
    rw [hM]
    push_cast
    have := Nat.le_ceil (4 * L)
    linarith
  have hM_ub : (M : ℝ) ≤ 4 * L + 2 := by
    rw [hM]
    push_cast
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * L)
    linarith

  have hA : 8 * D * (3 / 4) ^ M ≤ 1 := by
    have h34 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4)) := by
      have := Real.add_one_le_exp (-(1 / 4) : ℝ)
      linarith
    have h1 : (3 / 4 : ℝ) ^ M ≤ Real.exp (-(1 / 4)) ^ M :=
      pow_le_pow_left₀ (by norm_num) h34 M
    have h2 : Real.exp (-(1 / 4)) ^ M = Real.exp (-(M / 4)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have h3 : Real.exp (-(M / 4 : ℝ)) ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith)
    have h4 : Real.exp (-L) = (8 * D)⁻¹ := by
      rw [Real.exp_neg, hL, Real.exp_log (by linarith)]
    have h5 : (3 / 4 : ℝ) ^ M ≤ (8 * D)⁻¹ := by
      rw [h2] at h1
      rw [← h4]
      exact h1.trans h3
    calc 8 * D * (3 / 4) ^ M ≤ 8 * D * (8 * D)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by linarith)

  have hB : y ^ M ≤ Real.exp (1 / 4) * (8 * C) * Q ^ (8 * (1 - β)) := by
    have hy_exp : y ≤ Real.exp (1 - β) := by
      have := Real.add_one_le_exp (1 - β)
      rw [hy]
      linarith
    have h1 : y ^ M ≤ Real.exp (1 - β) ^ M := pow_le_pow_left₀ hy0.le hy_exp M
    have h2 : Real.exp (1 - β) ^ M = Real.exp (M * (1 - β)) := by
      rw [← Real.exp_nat_mul]
    have h3 : (M : ℝ) * (1 - β) ≤ 1 / 4 + 4 * (1 - β) * L := by
      calc (M : ℝ) * (1 - β) ≤ (4 * L + 2) * (1 - β) := mul_le_mul_of_nonneg_right hM_ub hδ.le
        _ = 4 * (1 - β) * L + 2 * (1 - β) := by ring
        _ ≤ 1 / 4 + 4 * (1 - β) * L := by linarith
    have h4 : Real.exp (1 / 4 + 4 * (1 - β) * L)
        = Real.exp (1 / 4) * ((8 * C) ^ (4 * (1 - β)) * Q ^ (8 * (1 - β))) := by
      rw [Real.exp_add]
      congr 1
      rw [Real.rpow_def_of_pos (by linarith : 0 < 8 * C), Real.rpow_def_of_pos hQ0,
        ← Real.exp_add]
      congr 1
      rw [hL, hD, show 8 * (C * Q ^ 2) = (8 * C) * Q ^ 2 by ring,
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      ring
    have h5 : (8 * C) ^ (4 * (1 - β)) ≤ 8 * C := by
      calc (8 * C) ^ (4 * (1 - β)) ≤ (8 * C) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = 8 * C := Real.rpow_one _
    have hQpos : 0 < Q ^ (8 * (1 - β)) := Real.rpow_pos_of_pos hQ0 _
    calc y ^ M ≤ Real.exp (M * (1 - β)) := h2 ▸ h1
      _ ≤ Real.exp (1 / 4 + 4 * (1 - β) * L) := Real.exp_le_exp.mpr h3
      _ = Real.exp (1 / 4) * ((8 * C) ^ (4 * (1 - β)) * Q ^ (8 * (1 - β))) := h4
      _ ≤ Real.exp (1 / 4) * (8 * C * Q ^ (8 * (1 - β))) := by gcongr
      _ = Real.exp (1 / 4) * (8 * C) * Q ^ (8 * (1 - β)) := by ring

  set r : ℝ := lam.re with hr
  set t : ℕ → ℝ := fun m => (b m - r) * y ^ m with ht
  have hre : HasSum t S.re := by
    have h := Complex.hasSum_re hS
    have e : (fun m : ℕ => (((b m : ℂ) - lam) * ((y : ℝ) : ℂ) ^ m).re) = t := by
      funext m
      rw [← ofReal_pow, re_mul_ofReal, sub_re, ofReal_re]
    rwa [e] at h
  have htb : ∀ m, |t m| ≤ D * (3 / 4) ^ m := by
    intro m
    have h1 : |b m - r| ≤ D * (2 / 3) ^ m := by
      have := Complex.abs_re_le_norm ((b m : ℂ) - lam)
      rw [sub_re, ofReal_re] at this
      exact this.trans (hbd m)
    have h2 : |t m| = |b m - r| * y ^ m := by
      rw [ht]
      beta_reduce
      rw [abs_mul, abs_pow, abs_of_pos hy0]
    rw [h2]
    calc |b m - r| * y ^ m ≤ D * (2 / 3) ^ m * (9 / 8) ^ m := by gcongr
      _ = D * (3 / 4) ^ m := by
        rw [mul_assoc, ← mul_pow]
        norm_num
  have htail : HasSum (fun m => t (m + M)) (S.re - ∑ i ∈ Finset.range M, t i) :=
    (hasSum_nat_add_iff' M).mpr hre
  have hgeo : HasSum (fun m : ℕ => -(D * (3 / 4) ^ M) * (3 / 4) ^ m)
      (-(D * (3 / 4) ^ M) * (1 - 3 / 4)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hle : -(D * (3 / 4) ^ M) * (1 - 3 / 4)⁻¹ ≤ S.re - ∑ i ∈ Finset.range M, t i := by
    refine hasSum_le (fun m => ?_) hgeo htail
    have := (abs_le.mp (htb (m + M))).1
    rw [pow_add] at this
    linarith
  have hfin : ∑ i ∈ Finset.range M, t i
      = ∑ i ∈ Finset.range M, b i * y ^ i - r * ((y ^ M - 1) / (y - 1)) := by
    rw [← geom_sum_eq hy1.ne' M, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ht]
    ring
  have hb0' : 1 ≤ ∑ i ∈ Finset.range M, b i * y ^ i := by
    have h0 : (0 : ℕ) ∈ Finset.range M := Finset.mem_range.mpr (by rw [hM]; omega)
    have := Finset.single_le_sum (f := fun i => b i * y ^ i)
      (fun i _ => mul_nonneg (hb i) (pow_nonneg hy0.le i)) h0
    simp only [pow_zero, mul_one] at this
    linarith
  have hy1' : y - 1 = 1 - β := by
    rw [hy]
    ring
  rw [hy1'] at hfin
  have h4 : (1 - 3 / 4 : ℝ)⁻¹ = 4 := by norm_num
  rw [h4] at hle
  have hmain : 1 / 2 - r * y ^ M / (1 - β) ≤ S.re - r / (1 - β) := by
    have : r * ((y ^ M - 1) / (1 - β)) = r * y ^ M / (1 - β) - r / (1 - β) := by ring
    linarith
  have hrn : r ≤ ‖lam‖ := Complex.re_le_norm lam
  have hfinal : r * y ^ M / (1 - β)
      ≤ Real.exp (1 / 4) * (8 * C) * ‖lam‖ * Q ^ (8 * (1 - β)) / (1 - β) := by
    apply div_le_div_of_nonneg_right _ hδ.le
    calc r * y ^ M ≤ ‖lam‖ * y ^ M := by gcongr
      _ ≤ ‖lam‖ * (Real.exp (1 / 4) * (8 * C) * Q ^ (8 * (1 - β))) := by gcongr
      _ = Real.exp (1 / 4) * (8 * C) * ‖lam‖ * Q ^ (8 * (1 - β)) := by ring
  linarith

theorem siegel_main_inequality : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂),
    χ₁ ≠ 1 → χ₂ ≠ 1 → χ₁ ^ 2 = 1 → χ₂ ^ 2 = 1 → prodChar χ₁ χ₂ ≠ 1 →
    ∀ β : ℝ, 7 / 8 ≤ β → β < 1 →
      1 / 2 - C₀ * ‖siegelLam χ₁ χ₂‖ * ((q₁ : ℝ) * q₂) ^ (8 * (1 - β)) / (1 - β)
        ≤ (siegelF χ₁ χ₂ β).re := by
  obtain ⟨C, hC, hser⟩ := siegel_series
  obtain ⟨K, hK, hcore⟩ := estermann_real_core (max C 1) (le_max_right _ _)
  refine ⟨K, hK, fun q₁ q₂ _ _ χ₁ χ₂ h₁ h₂ hs₁ hs₂ h₁₂ β hβ hβ1 => ?_⟩
  obtain ⟨b, hb, hb0, hbd, hsum⟩ := hser q₁ q₂ χ₁ χ₂ h₁ h₂ hs₁ hs₂ h₁₂
  have hQ : (1 : ℝ) ≤ (q₁ : ℝ) * q₂ := by
    have h1 : (1 : ℝ) ≤ q₁ := by exact_mod_cast NeZero.pos q₁
    have h2 : (1 : ℝ) ≤ q₂ := by exact_mod_cast NeZero.pos q₂
    nlinarith
  have hbd' : ∀ m : ℕ, ‖(b m : ℂ) - siegelLam χ₁ χ₂‖
      ≤ max C 1 * ((q₁ : ℝ) * q₂) ^ 2 * (2 / 3) ^ m := fun m =>
    (hbd m).trans (by gcongr; exact le_max_left _ _)
  have h := hcore _ _ b β _ hQ hb hb0 hbd' hβ hβ1 (hsum β hβ1)
  have hβ' : (1 : ℝ) - β ≠ 0 := by linarith
  have hre : (siegelF χ₁ χ₂ β - siegelLam χ₁ χ₂ / ((β : ℂ) - 1)).re
      - (siegelLam χ₁ χ₂).re / (1 - β) = (siegelF χ₁ χ₂ β).re := by
    have h1 : ((β : ℂ) - 1) = ((β - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [sub_re, h1, div_ofReal_re]
    have : β - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hre] at h
  exact h

end BHB.SW
end
end Src_BHB_SW_SiegelEstermann
