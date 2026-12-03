/- Public analytic layer from Kristian Muri Knausgård's Lean development "A formal proof, assuming the
   Riemann hypothesis, that at least 85.669% of the zeros of the Riemann zeta function are distinct"
   (28 November 2026, Apache-2.0), split by source section into modules for separate compilation.
   NOTICE.md reproduces the original notice and credits and records the one modified line.
   Redistributed by Michael Devine, mike@circumjovial.com, https://circumjovial.com
   SPDX-License-Identifier: Apache-2.0 -/
import PublicLayer013
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section Src_BHB_MainT1_CommonSmoothLog

open MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

noncomputable section

namespace BHB.MT

namespace SM2

theorem abs_mul_log_le {F : ℝ → ℝ} {C : ℝ} (hF : TameBy F C) {u t : ℝ} (ht : 0 < t) (htu : t ≤ u) :
    |F t * Real.log t - F t * Real.log u| ≤ C * u := by
  have hC := hF.nonneg
  have hu : 0 < u := lt_of_lt_of_le ht htu
  have h1 : |F t| ≤ C * t := hF.abs_le_mul ht.le
  have h2 : Real.log u - Real.log t ≤ u / t - 1 := by
    rw [← Real.log_div hu.ne' ht.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hu ht)
  have h3 : 0 ≤ Real.log u - Real.log t := sub_nonneg.mpr (Real.log_le_log ht htu)
  have h4 : F t * Real.log t - F t * Real.log u = -(F t * (Real.log u - Real.log t)) := by ring
  rw [h4, abs_neg, abs_mul, abs_of_nonneg h3]
  calc |F t| * (Real.log u - Real.log t) ≤ (C * t) * (u / t - 1) :=
        mul_le_mul h1 h2 h3 (mul_nonneg hC ht.le)
    _ = C * (u - t) := by field_simp
    _ ≤ C * u := mul_le_mul_of_nonneg_left (by linarith) hC

theorem integral_abs_le_of_deriv_bound {g D G : ℝ → ℝ} {a l : ℝ}
    (hg : ContinuousOn g (Set.Ioi a))
    (hD : ∀ x ∈ Set.Ioi a, |g x| ≤ D x)
    (hG : ∀ x ∈ Set.Ici a, HasDerivAt G (D x) x)
    (hl : Filter.Tendsto G Filter.atTop (nhds l)) :
    IntegrableOn g (Set.Ioi a) ∧ ∫ x in Set.Ioi a, |g x| ≤ l - G a := by
  have hDpos : ∀ x ∈ Set.Ioi a, 0 ≤ D x := fun x hx => le_trans (abs_nonneg _) (hD x hx)
  have hDint : IntegrableOn D (Set.Ioi a) := integrableOn_Ioi_deriv_of_nonneg' hG hDpos hl
  have hDval : ∫ x in Set.Ioi a, D x = l - G a :=
    integral_Ioi_of_hasDerivAt_of_nonneg' hG hDpos hl
  have hgint : IntegrableOn g (Set.Ioi a) := by
    refine Integrable.mono' hDint (hg.aestronglyMeasurable measurableSet_Ioi) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Filter.Eventually.of_forall fun x hx => by
      rw [Real.norm_eq_abs]
      exact hD x hx
  refine ⟨hgint, ?_⟩
  rw [← hDval]
  exact setIntegral_mono_on hgint.abs hDint measurableSet_Ioi hD

theorem abs_le_two_mul_div {F : ℝ → ℝ} {C : ℝ} (hF : TameBy F C) {t : ℝ} (ht : 0 ≤ t) :
    |F t| ≤ 2 * C * t / (1 + t) := by
  have hC := hF.nonneg
  have h1t : 0 < 1 + t := by linarith
  rcases le_total t 1 with h | h
  · refine le_trans (hF.abs_le_mul ht) ?_
    rw [le_div_iff₀ h1t]
    nlinarith [mul_nonneg hC ht]
  · refine le_trans (hF.abs_le ht) ?_
    have h4 : 1 + t ≤ (1 + t) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    calc C / (1 + t) ^ 4 ≤ C / (1 + t) := div_le_div_of_nonneg_left hC h1t h4
      _ ≤ 2 * C * t / (1 + t) := by
          apply div_le_div_of_nonneg_right _ h1t.le
          nlinarith

theorem continuousOn_d2 {F : ℝ → ℝ} {C : ℝ} (hF : TameBy F C) (u : ℝ) :
    ContinuousOn (fun x : ℝ => u ^ 2 * deriv (deriv F) (u * x) * Real.log x
        + 2 * u * deriv F (u * x) / x - F (u * x) / x ^ 2) (Set.Ioi 0) := by
  have hF0 : Continuous F := hF.contDiff.continuous
  have hF1 : Continuous (deriv F) := hF.contDiff.continuous_deriv (by norm_num)
  have hF1' : ContDiff ℝ 1 (deriv F) := by
    have h : ContDiff ℝ (1 + 1) F := by
      rw [one_add_one_eq_two]
      exact hF.contDiff
    exact h.deriv'
  have hF2 : Continuous (deriv (deriv F)) := hF1'.continuous_deriv_one
  have hux : Continuous (fun x : ℝ => u * x) := continuous_const.mul continuous_id
  have hlog : ContinuousOn Real.log (Set.Ioi (0 : ℝ)) :=
    Real.continuousOn_log.mono (fun x hx => ne_of_gt hx)
  have hne : ∀ x ∈ Set.Ioi (0 : ℝ), x ≠ 0 := fun x hx => ne_of_gt hx
  have hne2 : ∀ x ∈ Set.Ioi (0 : ℝ), x ^ 2 ≠ 0 := fun x hx => pow_ne_zero 2 (ne_of_gt hx)
  exact (((continuous_const.mul (hF2.comp hux)).continuousOn.mul hlog).add
    ((continuous_const.mul (hF1.comp hux)).continuousOn.div continuousOn_id hne)).sub
    ((hF0.comp hux).continuousOn.div (continuousOn_id.pow 2) hne2)

theorem abs_d2_le {F : ℝ → ℝ} {C : ℝ} (hF : TameBy F C) {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1)
    {x : ℝ} (hx : 1 ≤ x) :
    |u ^ 2 * deriv (deriv F) (u * x) * Real.log x + 2 * u * deriv F (u * x) / x
        - F (u * x) / x ^ 2|
      ≤ C * (u * (1 - Real.log u) * (u * ((1 + u * x) ^ 2)⁻¹) + 4 * u * (x⁻¹ - u * (1 + u * x)⁻¹)) := by
  have hC := hF.nonneg
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  have hs : 0 < u * x := mul_pos hu hx0
  have h1s : 0 < 1 + u * x := by linarith
  have hlu : Real.log u ≤ 0 := Real.log_nonpos hu.le hu1
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlx' : Real.log x ≤ u * x - Real.log u := by
    have h := Real.log_le_sub_one_of_pos hs
    rw [Real.log_mul hu.ne' hx0.ne'] at h
    linarith
  have hpow : 1 + u * x ≤ (1 + u * x) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)

  have t1 : |u ^ 2 * deriv (deriv F) (u * x) * Real.log x|
      ≤ C * (u * (1 - Real.log u) * (u * ((1 + u * x) ^ 2)⁻¹)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg u), abs_of_nonneg hlx]
    have h2 := hF.abs_deriv2_le hs.le
    calc u ^ 2 * |deriv (deriv F) (u * x)| * Real.log x
        ≤ u ^ 2 * (C / (1 + u * x) ^ 4) * (u * x - Real.log u) := by
          apply mul_le_mul _ hlx' hlx
          · exact mul_nonneg (sq_nonneg u) (div_nonneg hC (by positivity))
          · exact mul_le_mul_of_nonneg_left h2 (sq_nonneg u)
      _ ≤ C * (u * (1 - Real.log u) * (u * ((1 + u * x) ^ 2)⁻¹)) := by
          have key : u * x - Real.log u ≤ (1 - Real.log u) * (1 + u * x) ^ 2 := by
            nlinarith [mul_nonneg hs.le (neg_nonneg.mpr hlu), mul_nonneg (sq_nonneg (u * x)) (neg_nonneg.mpr hlu), sq_nonneg (u * x)]
          have e1 : u ^ 2 * (C / (1 + u * x) ^ 4) * (u * x - Real.log u)
              = C * u ^ 2 * ((u * x - Real.log u) / (1 + u * x) ^ 4) := by ring
          have e2 : C * (u * (1 - Real.log u) * (u * ((1 + u * x) ^ 2)⁻¹))
              = C * u ^ 2 * ((1 - Real.log u) * (1 + u * x) ^ 2 / (1 + u * x) ^ 4) := by
            field_simp
          rw [e1, e2]
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC (sq_nonneg u))
          exact div_le_div_of_nonneg_right key (by positivity)
  have t23 : x⁻¹ - u * (1 + u * x)⁻¹ = 1 / (x * (1 + u * x)) := by
    field_simp
    ring
  have t2 : |2 * u * deriv F (u * x) / x| ≤ C * (2 * u * (x⁻¹ - u * (1 + u * x)⁻¹)) := by
    rw [t23, abs_div, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * u), abs_of_pos hx0]
    have h1 := hF.abs_deriv_le hs.le
    have h1' : |deriv F (u * x)| ≤ C / (1 + u * x) :=
      le_trans h1 (div_le_div_of_nonneg_left hC h1s hpow)
    calc 2 * u * |deriv F (u * x)| / x ≤ 2 * u * (C / (1 + u * x)) / x := by
          apply div_le_div_of_nonneg_right _ hx0.le
          exact mul_le_mul_of_nonneg_left h1' (by positivity)
      _ = C * (2 * u * (1 / (x * (1 + u * x)))) := by
          field_simp
  have t3 : |F (u * x) / x ^ 2| ≤ C * (2 * u * (x⁻¹ - u * (1 + u * x)⁻¹)) := by
    rw [t23, abs_div, abs_of_pos (by positivity : (0:ℝ) < x ^ 2)]
    have h0 := abs_le_two_mul_div hF hs.le
    calc |F (u * x)| / x ^ 2 ≤ (2 * C * (u * x) / (1 + u * x)) / x ^ 2 :=
          div_le_div_of_nonneg_right h0 (by positivity)
      _ = C * (2 * u * (1 / (x * (1 + u * x)))) := by
          field_simp
  calc |u ^ 2 * deriv (deriv F) (u * x) * Real.log x + 2 * u * deriv F (u * x) / x
        - F (u * x) / x ^ 2|
      ≤ |u ^ 2 * deriv (deriv F) (u * x) * Real.log x| + |2 * u * deriv F (u * x) / x|
        + |F (u * x) / x ^ 2| := by
        refine le_trans (abs_sub _ _) ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ C * (u * (1 - Real.log u) * (u * ((1 + u * x) ^ 2)⁻¹))
        + C * (2 * u * (x⁻¹ - u * (1 + u * x)⁻¹)) + C * (2 * u * (x⁻¹ - u * (1 + u * x)⁻¹)) :=
        add_le_add (add_le_add t1 t2) t3
    _ = C * (u * (1 - Real.log u) * (u * ((1 + u * x) ^ 2)⁻¹) + 4 * u * (x⁻¹ - u * (1 + u * x)⁻¹)) := by
        ring

theorem abs_log_nat_le (m : ℕ) : |Real.log (m : ℝ)| ≤ 1 * (1 + (m : ℝ)) ^ 2 := by
  have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [abs_of_nonneg (Real.log_natCast_nonneg m)]
  have := Real.log_le_self h0
  nlinarith

theorem hasDerivAt_flog {F : ℝ → ℝ} {C : ℝ} (hF : TameBy F C) (u : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => F (u * x) * Real.log x)
      (u * deriv F (u * x) * Real.log x + F (u * x) / x) x := by
  have hF0 : HasDerivAt F (deriv F (u * x)) (u * x) :=
    (hF.contDiff.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hux : HasDerivAt (fun y : ℝ => u * y) u x := by
    simpa using (hasDerivAt_id x).const_mul u
  have h1 : HasDerivAt (fun y : ℝ => F (u * y)) (deriv F (u * x) * u) x := hF0.comp x hux
  have h2 := h1.mul (Real.hasDerivAt_log hx.ne')
  refine h2.congr_deriv ?_
  simp only [div_eq_mul_inv]
  ring

theorem hasDerivAt_flog' {F : ℝ → ℝ} {C : ℝ} (hF : TameBy F C) (u : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => u * deriv F (u * x) * Real.log x + F (u * x) / x)
      (u ^ 2 * deriv (deriv F) (u * x) * Real.log x + 2 * u * deriv F (u * x) / x
        - F (u * x) / x ^ 2) x := by
  have hF0 : HasDerivAt F (deriv F (u * x)) (u * x) :=
    (hF.contDiff.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hF1 : HasDerivAt (deriv F) (deriv (deriv F) (u * x)) (u * x) :=
    hF.contDiff.differentiable_deriv_two.differentiableAt.hasDerivAt
  have hux : HasDerivAt (fun y : ℝ => u * y) u x := by
    simpa using (hasDerivAt_id x).const_mul u
  have h0 : HasDerivAt (fun y : ℝ => F (u * y)) (deriv F (u * x) * u) x := hF0.comp x hux
  have h1 : HasDerivAt (fun y : ℝ => deriv F (u * y)) (deriv (deriv F) (u * x) * u) x :=
    hF1.comp x hux
  have hlog := Real.hasDerivAt_log hx.ne'
  have h2 := ((h1.const_mul u).mul hlog).add (h0.div (hasDerivAt_id x) hx.ne')
  refine h2.congr_deriv ?_
  simp only [id]
  field_simp
  ring

theorem sum_divisors_moebius (n : ℕ) :
    ∑ e ∈ n.divisors, (μ e : ℝ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.coe_zeta_mul_moebius
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
  rw [Nat.sum_divisorsAntidiagonal' (f := fun a b =>
    ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) a * μ b)] at h
  have h2 : ∑ e ∈ n.divisors, (μ e : ℤ) = if n = 1 then 1 else 0 := by
    rw [← h]
    refine Finset.sum_congr rfl fun e he => ?_
    have he' := Nat.mem_divisors.mp he
    have hne : n / e ≠ 0 := by
      have := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero he'.2) he'.1)
        (Nat.pos_of_dvd_of_pos he'.1 (Nat.pos_of_ne_zero he'.2))
      omega
    simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hne]
  have h3 := congrArg (fun z : ℤ => (z : ℝ)) h2
  simp only [Int.cast_sum] at h3
  rw [h3]
  split_ifs <;> simp

theorem coprime_indicator {d : ℕ} (hd : d ≠ 0) (j : ℕ) :
    (if Nat.Coprime j d then (1 : ℝ) else 0)
      = ∑ e ∈ d.divisors, if e ∣ j then (μ e : ℝ) else 0 := by
  have hg : Nat.gcd j d ≠ 0 := Nat.gcd_ne_zero_right hd
  have hset : (Nat.gcd j d).divisors = d.divisors.filter (fun e => e ∣ j) := by
    ext e
    simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
    tauto
  rw [← Finset.sum_filter, ← hset, sum_divisors_moebius]

theorem sum_divisors_moebius_div {d : ℕ} (hd : d ≠ 0) :
    ∑ e ∈ d.divisors, (μ e : ℝ) / e = (φ d : ℝ) / d := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ)
    (f := fun n => (φ n : ℝ)) (g := fun n => (n : ℝ))).mp (fun n _ => by
      rw [← Nat.cast_sum]
      exact_mod_cast Nat.sum_totient n) d (Nat.pos_of_ne_zero hd)
  rw [Nat.sum_divisorsAntidiagonal (f := fun a b => ((μ a : ℤ) : ℝ) * (b : ℝ))] at h
  rw [← h, Finset.sum_div]
  refine Finset.sum_congr rfl fun e he => ?_
  have hed := Nat.dvd_of_mem_divisors he
  have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors he).ne'
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  rw [Nat.cast_div hed he0]
  field_simp

theorem tsum_coprime_eq {g : ℕ → ℝ} (hg : Summable g) {d : ℕ} (hd : d ≠ 0) :
    (∑' j : ℕ, if Nat.Coprime j d then g j else 0)
      = ∑ e ∈ d.divisors, (μ e : ℝ) * ∑' j : ℕ, g (e * j) := by
  have hterm : ∀ j : ℕ, (if Nat.Coprime j d then g j else 0)
      = ∑ e ∈ d.divisors, (if e ∣ j then (μ e : ℝ) * g j else 0) := by
    intro j
    calc (if Nat.Coprime j d then g j else 0)
        = (if Nat.Coprime j d then (1 : ℝ) else 0) * g j := by
          split_ifs <;> simp
      _ = ∑ e ∈ d.divisors, (if e ∣ j then (μ e : ℝ) else 0) * g j := by
          rw [coprime_indicator hd j, Finset.sum_mul]
      _ = ∑ e ∈ d.divisors, (if e ∣ j then (μ e : ℝ) * g j else 0) :=
          Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
  have hsumm : ∀ e ∈ d.divisors,
      Summable (fun j : ℕ => if e ∣ j then (μ e : ℝ) * g j else 0) := by
    intro e _
    have h1 : Summable (fun j => (μ e : ℝ) * g j) := hg.mul_left _
    have h2 := h1.indicator {j : ℕ | e ∣ j}
    refine h2.congr fun j => ?_
    simp [Set.indicator_apply]
  rw [tsum_congr hterm, Summable.tsum_finsetSum hsumm]
  refine Finset.sum_congr rfl fun e he => ?_
  have he0 : 0 < e := Nat.pos_of_mem_divisors he
  have hinj : Function.Injective (fun j : ℕ => e * j) :=
    fun a b h => Nat.eq_of_mul_eq_mul_left he0 h
  have hsupp : Function.support (fun j : ℕ => if e ∣ j then (μ e : ℝ) * g j else 0)
      ⊆ Set.range (fun j : ℕ => e * j) := by
    intro j hj
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hj
    obtain ⟨⟨k, rfl⟩, _⟩ := hj
    exact ⟨k, rfl⟩
  rw [← hinj.tsum_eq hsupp, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  simp

end SM2

theorem integral_log_scale : ∃ A : ℝ, ∀ (F : ℝ → ℝ) (C : ℝ), TameBy F C → ∀ u : ℝ, 0 < u → u ≤ 1 →
    IntegrableOn (fun x => F (u * x) * Real.log x) (Set.Ioi 1) ∧
    |(∫ x in Set.Ioi (1 : ℝ), F (u * x) * Real.log x) - (mom1 F - kapF F * Real.log u) / u|
      ≤ A * C * u := by
  refine ⟨1, fun F C hF u hu _ => ?_⟩
  have hC := hF.nonneg
  set g : ℝ → ℝ := fun t => F t * Real.log t - F t * Real.log u with hg
  have hgint : IntegrableOn g (Set.Ioi 0) :=
    hF.integrableOn_log.sub (hF.integrableOn.mul_const (Real.log u))
  have hgI : ∫ t in Set.Ioi (0 : ℝ), g t = mom1 F - kapF F * Real.log u := by
    simp only [hg]
    rw [integral_sub hF.integrableOn_log (hF.integrableOn.mul_const (Real.log u)),
      integral_mul_const]
    rfl
  have hgu : IntegrableOn g (Set.Ioi u) := hgint.mono_set (Set.Ioi_subset_Ioi hu.le)
  have hg0u : IntegrableOn g (Set.Ioc 0 u) := hgint.mono_set Set.Ioc_subset_Ioi_self
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), g t
      = (∫ t in Set.Ioc 0 u, g t) + ∫ t in Set.Ioi u, g t := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hu.le]
    exact setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hg0u hgu
  have hcomp : Set.EqOn (fun x => g (u * x)) (fun x => F (u * x) * Real.log x) (Set.Ioi 1) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := lt_trans one_pos hx
    simp only [hg]
    rw [Real.log_mul hu.ne' hx0.ne']
    ring
  have hint1 : IntegrableOn (fun x => g (u * x)) (Set.Ioi 1) := by
    rw [integrableOn_Ioi_comp_mul_left_iff g 1 hu, mul_one]
    exact hgu
  have hI1 : ∫ x in Set.Ioi (1 : ℝ), F (u * x) * Real.log x = u⁻¹ * ∫ t in Set.Ioi u, g t := by
    rw [← setIntegral_congr_fun measurableSet_Ioi hcomp, integral_comp_mul_left_Ioi g 1 hu,
      mul_one, smul_eq_mul]
  have hsmall : |∫ t in Set.Ioc 0 u, g t| ≤ C * u * u := by
    have h := norm_setIntegral_le_of_norm_le_const (s := Set.Ioc 0 u) (f := g)
      (C := C * u) (measure_Ioc_lt_top : volume (Set.Ioc (0 : ℝ) u) < ⊤) (fun t ht => by
        rw [Real.norm_eq_abs]
        exact SM2.abs_mul_log_le hF ht.1 ht.2)
    rwa [Real.volume_real_Ioc_of_le hu.le, sub_zero, Real.norm_eq_abs] at h
  refine ⟨hint1.congr_fun hcomp measurableSet_Ioi, ?_⟩
  have key : (∫ x in Set.Ioi (1 : ℝ), F (u * x) * Real.log x)
      - (mom1 F - kapF F * Real.log u) / u = -(u⁻¹ * ∫ t in Set.Ioc 0 u, g t) := by
    rw [hI1, ← hgI, hsplit]
    field_simp
    ring
  rw [key, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hu)]
  calc u⁻¹ * |∫ t in Set.Ioc 0 u, g t| ≤ u⁻¹ * (C * u * u) :=
        mul_le_mul_of_nonneg_left hsmall (inv_pos.mpr hu).le
    _ = 1 * C * u := by field_simp

theorem integral_abs_deriv2_log_scale : ∃ A : ℝ, ∀ (F : ℝ → ℝ) (C : ℝ), TameBy F C →
    ∀ u : ℝ, 0 < u → u ≤ 1 →
      IntegrableOn (fun x => u ^ 2 * deriv (deriv F) (u * x) * Real.log x
        + 2 * u * deriv F (u * x) / x - F (u * x) / x ^ 2) (Set.Ioi 1) ∧
      ∫ x in Set.Ioi (1 : ℝ), |u ^ 2 * deriv (deriv F) (u * x) * Real.log x
        + 2 * u * deriv F (u * x) / x - F (u * x) / x ^ 2| ≤ A * C * u * Real.log (2 / u) := by
  refine ⟨7, fun F C hF u hu hu1 => ?_⟩
  have hC := hF.nonneg
  have hlu : Real.log u ≤ 0 := Real.log_nonpos hu.le hu1
  set G : ℝ → ℝ := fun x => C * (-(u * (1 - Real.log u)) * (1 + u * x)⁻¹
      + 4 * u * (Real.log x - Real.log (1 + u * x))) with hGdef
  have hG : ∀ x ∈ Set.Ici (1 : ℝ), HasDerivAt G (C * (u * (1 - Real.log u)
      * (u * ((1 + u * x) ^ 2)⁻¹) + 4 * u * (x⁻¹ - u * (1 + u * x)⁻¹))) x := by
    intro x hx
    have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx
    have h1s : 0 < 1 + u * x := by
      have := mul_pos hu hx0
      linarith
    have h1 : HasDerivAt (fun y : ℝ => 1 + u * y) u x := by
      simpa using ((hasDerivAt_id x).const_mul u).const_add 1
    have h2 := h1.inv h1s.ne'
    have h3 := h1.log h1s.ne'
    have h4 := Real.hasDerivAt_log hx0.ne'
    have h5 := ((h2.const_mul (-(u * (1 - Real.log u)))).add
      ((h4.sub h3).const_mul (4 * u))).const_mul C
    refine h5.congr_deriv ?_
    simp only [div_eq_mul_inv]
    ring
  have hl : Filter.Tendsto G Filter.atTop
      (nhds (C * (-(u * (1 - Real.log u)) * 0 + 4 * u * (-Real.log (u + 0))))) := by
    have hinv : Filter.Tendsto (fun x : ℝ => (1 + u * x)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_left _ 1 (Filter.tendsto_id.const_mul_atTop hu))
    have h5 : Filter.Tendsto (fun x : ℝ => u + x⁻¹) Filter.atTop (nhds (u + 0)) :=
      tendsto_const_nhds.add tendsto_inv_atTop_zero
    have h6 : Filter.Tendsto (fun x : ℝ => -Real.log (u + x⁻¹)) Filter.atTop
        (nhds (-Real.log (u + 0))) :=
      ((Real.continuousAt_log (by simpa using hu.ne')).tendsto.comp h5).neg
    have h7 : Filter.Tendsto (fun x : ℝ => Real.log x - Real.log (1 + u * x)) Filter.atTop
        (nhds (-Real.log (u + 0))) := by
      refine h6.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      have h1s : 0 < 1 + u * x := by
        have := mul_pos hu hx
        linarith
      have h8 : u + x⁻¹ = (1 + u * x) / x := by
        field_simp
        ring
      rw [h8, Real.log_div h1s.ne' hx.ne']
      ring
    exact ((hinv.const_mul _).add (h7.const_mul _)).const_mul C
  obtain ⟨hint, hle⟩ := SM2.integral_abs_le_of_deriv_bound
    ((SM2.continuousOn_d2 hF u).mono (Set.Ioi_subset_Ioi zero_le_one))
    (fun x hx => SM2.abs_d2_le hF hu hu1 (le_of_lt hx)) hG hl
  refine ⟨hint, le_trans hle ?_⟩
  have hval : C * (-(u * (1 - Real.log u)) * 0 + 4 * u * (-Real.log (u + 0))) - G 1
      = C * u * (-4 * Real.log u + (1 - Real.log u) * (1 + u)⁻¹ + 4 * Real.log (1 + u)) := by
    simp only [hGdef, add_zero, mul_zero, mul_one, Real.log_one]
    ring
  have hrhs : 7 * C * u * Real.log (2 / u) = C * u * (7 * (Real.log 2 - Real.log u)) := by
    rw [Real.log_div two_ne_zero hu.ne']
    ring
  rw [hval, hrhs]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC hu.le)
  have hl2 : Real.log (1 + u) ≤ Real.log 2 := Real.log_le_log (by linarith) (by linarith)
  have hinv1 : (1 + u)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hmul : (1 - Real.log u) * (1 + u)⁻¹ ≤ 1 - Real.log u :=
    mul_le_of_le_one_right (by linarith) hinv1
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  linarith

theorem smooth_sum_log : ∃ A : ℝ, ∀ (F : ℝ → ℝ) (C : ℝ), TameBy F C → ∀ u : ℝ, 0 < u → u ≤ 1 →
    |∑' j : ℕ, F (j * u) * Real.log j - (mom1 F - kapF F * Real.log u) / u|
      ≤ A * C * u * Real.log (2 / u) := by
  obtain ⟨A1, hA1⟩ := integral_log_scale
  obtain ⟨A2, hA2⟩ := integral_abs_deriv2_log_scale
  refine ⟨|A2| / 8 + 2 * |A1|, fun F C hF u hu hu1 => ?_⟩
  have hC := hF.nonneg
  obtain ⟨hfint, hfI⟩ := hA1 F C hF u hu hu1
  obtain ⟨hf2int, hf2I⟩ := hA2 F C hF u hu hu1
  set f : ℝ → ℝ := fun x => F (u * x) * Real.log x with hf

  have hsum0 : Summable (fun m : ℕ => F (m * u) * Real.log m) :=
    hF.summable_mul hu (a := fun m : ℕ => Real.log m) (B := 1) SM2.abs_log_nat_le
  have hshift : ∀ j : ℕ, f (((1 : ℕ) : ℝ) + 1 + j)
      = F (((j + 2 : ℕ) : ℝ) * u) * Real.log ((j + 2 : ℕ) : ℝ) := by
    intro j
    have e : ((1 : ℕ) : ℝ) + 1 + j = ((j + 2 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [e]
    simp only [hf]
    rw [mul_comm u]
  have hs : Summable (fun j : ℕ => f (((1 : ℕ) : ℝ) + 1 + j)) := by
    simp only [hshift]
    exact (summable_nat_add_iff 2).mpr hsum0

  have hlim : Filter.Tendsto f Filter.atTop (nhds 0) := by
    have hb : Filter.Tendsto (fun x : ℝ => C / u ^ 2 * x⁻¹) Filter.atTop (nhds 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (C / u ^ 2)
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
    have hs : 0 < u * x := mul_pos hu hx0
    rw [Real.norm_eq_abs]
    simp only [hf]
    rw [abs_mul, abs_of_nonneg (Real.log_nonneg hx)]
    have h1 : |F (u * x)| ≤ C / (u * x) ^ 2 := by
      refine le_trans (hF.abs_le hs.le) (div_le_div_of_nonneg_left hC (by positivity) ?_)
      have a : (u * x) ^ 2 ≤ (1 + u * x) ^ 2 := by nlinarith
      have b : (1 + u * x) ^ 2 ≤ (1 + u * x) ^ 4 :=
        pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    calc |F (u * x)| * Real.log x ≤ C / (u * x) ^ 2 * x :=
          mul_le_mul h1 (Real.log_le_self hx0.le) (Real.log_nonneg hx) (by positivity)
      _ = C / u ^ 2 * x⁻¹ := by
          field_simp

  have htrap := trapezoid_sum (f := f)
    (f' := fun x => u * deriv F (u * x) * Real.log x + F (u * x) / x)
    (f'' := fun x => u ^ 2 * deriv (deriv F) (u * x) * Real.log x + 2 * u * deriv F (u * x) / x
      - F (u * x) / x ^ 2) 1
    (fun x hx => SM2.hasDerivAt_flog hF u (lt_of_lt_of_le (by norm_num) hx))
    (fun x hx => SM2.hasDerivAt_flog' hF u (lt_of_lt_of_le (by norm_num) hx))
    ((SM2.continuousOn_d2 hF u).mono (fun x hx => Set.mem_Ioi.mpr
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < ((1 : ℕ) : ℝ)) (Set.mem_Ici.mp hx))))
    (by rw [Nat.cast_one]; exact hfint) (by rw [Nat.cast_one]; exact hf2int) hs hlim
  have hf1 : f ((1 : ℕ) : ℝ) = 0 := by simp [hf]
  have htsum : ∑' j : ℕ, F (j * u) * Real.log j = ∑' j : ℕ, f (((1 : ℕ) : ℝ) + 1 + j) := by
    rw [← hsum0.sum_add_tsum_nat_add 2, tsum_congr hshift]
    simp [Finset.sum_range_succ]
  have hstep : |∑' j : ℕ, F (j * u) * Real.log j - ∫ x in Set.Ioi (1 : ℝ), f x|
      ≤ (1 / 8) * (A2 * C * u * Real.log (2 / u)) := by
    rw [hf1, zero_div, add_zero, ← htsum, Nat.cast_one] at htrap
    exact le_trans htrap (mul_le_mul_of_nonneg_left hf2I (by norm_num))
  have hL : (1 : ℝ) ≤ 2 * Real.log (2 / u) := by
    have h2u : (2 : ℝ) ≤ 2 / u := by
      rw [le_div_iff₀ hu]
      nlinarith
    have h1 := Real.log_le_log (by norm_num) h2u
    have h2 := Real.log_two_gt_d9
    linarith
  have hCu : 0 ≤ C * u := mul_nonneg hC hu.le
  have hLnn : 0 ≤ Real.log (2 / u) := by linarith
  calc |∑' j : ℕ, F (j * u) * Real.log j - (mom1 F - kapF F * Real.log u) / u|
      = |(∑' j : ℕ, F (j * u) * Real.log j - ∫ x in Set.Ioi (1 : ℝ), f x)
          + ((∫ x in Set.Ioi (1 : ℝ), f x) - (mom1 F - kapF F * Real.log u) / u)| := by
        congr 1
        ring
    _ ≤ |∑' j : ℕ, F (j * u) * Real.log j - ∫ x in Set.Ioi (1 : ℝ), f x|
          + |(∫ x in Set.Ioi (1 : ℝ), f x) - (mom1 F - kapF F * Real.log u) / u| :=
        abs_add_le _ _
    _ ≤ (1 / 8) * (A2 * C * u * Real.log (2 / u)) + A1 * C * u := add_le_add hstep hfI
    _ ≤ (|A2| / 8 + 2 * |A1|) * C * u * Real.log (2 / u) := by
        have e1 : A2 * (C * u * Real.log (2 / u)) ≤ |A2| * (C * u * Real.log (2 / u)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hCu hLnn)
        have e2 : A1 * (C * u) ≤ |A1| * (C * u) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hCu
        have e3 : |A1| * (C * u) ≤ |A1| * (C * u) * (2 * Real.log (2 / u)) :=
          le_mul_of_one_le_right (mul_nonneg (abs_nonneg _) hCu) hL
        linarith

theorem smooth_sum_log_coprime : ∃ A : ℝ, ∀ (F : ℝ → ℝ) (C : ℝ), TameBy F C →
    ∀ d : ℕ, 1 ≤ d → ∀ u : ℝ, 0 < u → (d : ℝ) * u ≤ 1 →
      |(∑' j : ℕ, if Nat.Coprime j d then F (j * u) * Real.log j else 0)
          - (φ d : ℝ) / d * ((mom1 F - kapF F * Real.log u) / u)|
        ≤ A * C * u * (∑ e ∈ d.divisors, (e : ℝ)) * Real.log (2 / u) := by
  obtain ⟨Aa, hAa⟩ := smooth_sum
  obtain ⟨Ac, hAc⟩ := smooth_sum_log
  refine ⟨|Aa| + |Ac|, fun F C hF d hd u hu hdu => ?_⟩
  have hC := hF.nonneg
  have hd0 : d ≠ 0 := by omega
  have hsum0 : Summable (fun m : ℕ => F (m * u) * Real.log m) :=
    hF.summable_mul hu (a := fun m : ℕ => Real.log m) (B := 1) SM2.abs_log_nat_le
  have hsplit := SM2.tsum_coprime_eq hsum0 hd0

  have hper : ∀ e ∈ d.divisors,
      |(∑' j : ℕ, F (((e * j : ℕ) : ℝ) * u) * Real.log ((e * j : ℕ) : ℝ))
          - (mom1 F - kapF F * Real.log u) / ((e : ℝ) * u)|
        ≤ (|Aa| + |Ac|) * C * u * e * Real.log (2 / u) := by
    intro e he
    have he1 : (1 : ℝ) ≤ e := by exact_mod_cast Nat.pos_of_mem_divisors he
    have he0 : (0 : ℝ) < e := lt_of_lt_of_le one_pos he1
    have hed : (e : ℝ) ≤ d := by exact_mod_cast Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors he)
    have hv : 0 < (e : ℝ) * u := mul_pos he0 hu
    have hv1 : (e : ℝ) * u ≤ 1 := le_trans (mul_le_mul_of_nonneg_right hed hu.le) hdu
    have hterm : ∀ j : ℕ, F (((e * j : ℕ) : ℝ) * u) * Real.log ((e * j : ℕ) : ℝ)
        = Real.log e * F (j * ((e : ℝ) * u)) + F (j * ((e : ℝ) * u)) * Real.log j := by
      intro j
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp [hF.zero]
      · have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
        have e1 : ((e * j : ℕ) : ℝ) * u = j * ((e : ℝ) * u) := by
          push_cast
          ring
        rw [e1, Nat.cast_mul, Real.log_mul he0.ne' hj0]
        ring
    have hs0 : Summable (fun j : ℕ => F (j * ((e : ℝ) * u))) := by
      have h := hF.summable_mul hv (a := fun _ : ℕ => (1 : ℝ)) (B := 1) (fun m => by
        have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        rw [abs_one]
        nlinarith)
      simpa using h
    have hs1 : Summable (fun j : ℕ => F (j * ((e : ℝ) * u)) * Real.log j) :=
      hF.summable_mul hv (a := fun m : ℕ => Real.log m) (B := 1) SM2.abs_log_nat_le
    have htsum : (∑' j : ℕ, F (((e * j : ℕ) : ℝ) * u) * Real.log ((e * j : ℕ) : ℝ))
        = Real.log e * ∑' j : ℕ, F (j * ((e : ℝ) * u))
          + ∑' j : ℕ, F (j * ((e : ℝ) * u)) * Real.log j := by
      rw [tsum_congr hterm, Summable.tsum_add (hs0.mul_left _) hs1, tsum_mul_left]
    have ha := hAa F C hF ((e : ℝ) * u) hv
    have hc := hAc F C hF ((e : ℝ) * u) hv hv1

    have hle0 : 0 ≤ Real.log e := Real.log_nonneg he1
    have hleL : Real.log e ≤ Real.log (2 / u) := by
      apply Real.log_le_log he0
      rw [le_div_iff₀ hu]
      linarith
    have hLv0 : 0 ≤ Real.log (2 / ((e : ℝ) * u)) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hv]
      linarith
    have hLvL : Real.log (2 / ((e : ℝ) * u)) ≤ Real.log (2 / u) := by
      apply Real.log_le_log (by positivity)
      apply div_le_div_of_nonneg_left (by norm_num) hu
      nlinarith
    have hCv : 0 ≤ C * ((e : ℝ) * u) := mul_nonneg hC hv.le
    have ha' : |∑' j : ℕ, F (j * ((e : ℝ) * u)) - kapF F / ((e : ℝ) * u)|
        ≤ |Aa| * (C * ((e : ℝ) * u)) := by
      have hmin0 : 0 ≤ min ((e : ℝ) * u) (1 / ((e : ℝ) * u)) := le_min hv.le (by positivity)
      calc |∑' j : ℕ, F (j * ((e : ℝ) * u)) - kapF F / ((e : ℝ) * u)|
          ≤ Aa * C * min ((e : ℝ) * u) (1 / ((e : ℝ) * u)) := ha
        _ ≤ |Aa| * C * min ((e : ℝ) * u) (1 / ((e : ℝ) * u)) := by
            apply mul_le_mul_of_nonneg_right _ hmin0
            exact mul_le_mul_of_nonneg_right (le_abs_self _) hC
        _ ≤ |Aa| * C * ((e : ℝ) * u) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg (abs_nonneg _) hC)
        _ = |Aa| * (C * ((e : ℝ) * u)) := by ring
    have hc' : |∑' j : ℕ, F (j * ((e : ℝ) * u)) * Real.log j
          - (mom1 F - kapF F * Real.log ((e : ℝ) * u)) / ((e : ℝ) * u)|
        ≤ |Ac| * (C * ((e : ℝ) * u)) * Real.log (2 / u) := by
      calc |∑' j : ℕ, F (j * ((e : ℝ) * u)) * Real.log j
            - (mom1 F - kapF F * Real.log ((e : ℝ) * u)) / ((e : ℝ) * u)|
          ≤ Ac * C * ((e : ℝ) * u) * Real.log (2 / ((e : ℝ) * u)) := hc
        _ = Ac * ((C * ((e : ℝ) * u)) * Real.log (2 / ((e : ℝ) * u))) := by ring
        _ ≤ |Ac| * ((C * ((e : ℝ) * u)) * Real.log (2 / ((e : ℝ) * u))) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hCv hLv0)
        _ ≤ |Ac| * ((C * ((e : ℝ) * u)) * Real.log (2 / u)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLvL hCv) (abs_nonneg _)
        _ = |Ac| * (C * ((e : ℝ) * u)) * Real.log (2 / u) := by ring
    have hid : (∑' j : ℕ, F (((e * j : ℕ) : ℝ) * u) * Real.log ((e * j : ℕ) : ℝ))
          - (mom1 F - kapF F * Real.log u) / ((e : ℝ) * u)
        = Real.log e * (∑' j : ℕ, F (j * ((e : ℝ) * u)) - kapF F / ((e : ℝ) * u))
          + (∑' j : ℕ, F (j * ((e : ℝ) * u)) * Real.log j
            - (mom1 F - kapF F * Real.log ((e : ℝ) * u)) / ((e : ℝ) * u)) := by
      rw [htsum, Real.log_mul he0.ne' hu.ne']
      generalize (∑' j : ℕ, F (j * ((e : ℝ) * u))) = S0
      generalize (∑' j : ℕ, F (j * ((e : ℝ) * u)) * Real.log j) = S1
      field_simp
      ring
    rw [hid]
    calc |Real.log e * (∑' j : ℕ, F (j * ((e : ℝ) * u)) - kapF F / ((e : ℝ) * u))
          + (∑' j : ℕ, F (j * ((e : ℝ) * u)) * Real.log j
            - (mom1 F - kapF F * Real.log ((e : ℝ) * u)) / ((e : ℝ) * u))|
        ≤ |Real.log e * (∑' j : ℕ, F (j * ((e : ℝ) * u)) - kapF F / ((e : ℝ) * u))|
          + |∑' j : ℕ, F (j * ((e : ℝ) * u)) * Real.log j
            - (mom1 F - kapF F * Real.log ((e : ℝ) * u)) / ((e : ℝ) * u)| := abs_add_le _ _
      _ ≤ Real.log (2 / u) * (|Aa| * (C * ((e : ℝ) * u)))
          + |Ac| * (C * ((e : ℝ) * u)) * Real.log (2 / u) := by
          apply add_le_add _ hc'
          rw [abs_mul, abs_of_nonneg hle0]
          exact mul_le_mul hleL ha' (abs_nonneg _) (le_trans hle0 hleL)
      _ = (|Aa| + |Ac|) * C * u * e * Real.log (2 / u) := by ring

  have hmain : (φ d : ℝ) / d * ((mom1 F - kapF F * Real.log u) / u)
      = ∑ e ∈ d.divisors, (μ e : ℝ) * ((mom1 F - kapF F * Real.log u) / ((e : ℝ) * u)) := by
    rw [← SM2.sum_divisors_moebius_div hd0, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors he).ne'
    field_simp
  rw [hsplit, hmain, ← Finset.sum_sub_distrib]
  calc |∑ e ∈ d.divisors, ((μ e : ℝ) * ∑' j : ℕ, F (((e * j : ℕ) : ℝ) * u)
          * Real.log ((e * j : ℕ) : ℝ)
        - (μ e : ℝ) * ((mom1 F - kapF F * Real.log u) / ((e : ℝ) * u)))|
      ≤ ∑ e ∈ d.divisors, |(μ e : ℝ) * ∑' j : ℕ, F (((e * j : ℕ) : ℝ) * u)
          * Real.log ((e * j : ℕ) : ℝ)
        - (μ e : ℝ) * ((mom1 F - kapF F * Real.log u) / ((e : ℝ) * u))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ d.divisors, (|Aa| + |Ac|) * C * u * e * Real.log (2 / u) := by
        apply Finset.sum_le_sum
        intro e he
        rw [← mul_sub, abs_mul]
        have hmu : |(μ e : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        calc |(μ e : ℝ)| * |(∑' j : ℕ, F (((e * j : ℕ) : ℝ) * u) * Real.log ((e * j : ℕ) : ℝ))
              - (mom1 F - kapF F * Real.log u) / ((e : ℝ) * u)|
            ≤ 1 * ((|Aa| + |Ac|) * C * u * e * Real.log (2 / u)) :=
              mul_le_mul hmu (hper e he) (abs_nonneg _) zero_le_one
          _ = (|Aa| + |Ac|) * C * u * e * Real.log (2 / u) := one_mul _
    _ = (|Aa| + |Ac|) * C * u * (∑ e ∈ d.divisors, (e : ℝ)) * Real.log (2 / u) := by
        rw [Finset.mul_sum, Finset.sum_mul]

end BHB.MT
end
end Src_BHB_MainT1_CommonSmoothLog

section Src_BHB_MainT1_SumsMAux1

open scoped BigOperators ArithmeticFunction Nat Real

noncomputable section

namespace BHB.MT.SU

def divFiberEquiv (m : ℕ) (hm : m ≠ 0) :
    ((fun p : ℕ × ℕ => (p.2 + 1) * p.1) ⁻¹' {m}) ≃ {n // n ∈ m.divisors} where
  toFun b := ⟨b.1.1, by
    have h : (b.1.2 + 1) * b.1.1 = m := b.2
    rw [Nat.mem_divisors]
    exact ⟨⟨b.1.2 + 1, h.symm.trans (mul_comm _ _)⟩, hm⟩⟩
  invFun n := ⟨(n.1, m / n.1 - 1), by
    have hn := Nat.mem_divisors.mp n.2
    have hpos : 0 < m / n.1 :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hn.1)
        (Nat.pos_of_dvd_of_pos hn.1 (Nat.pos_of_ne_zero hm))
    change (m / n.1 - 1 + 1) * n.1 = m
    rw [Nat.sub_add_cancel hpos, Nat.div_mul_cancel hn.1]⟩
  left_inv b := by
    obtain ⟨⟨n, i⟩, h⟩ := b
    have h : (i + 1) * n = m := h
    have hb1 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0, mul_zero] at h; exact absurd h.symm hm
      · exact h0
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change m / n - 1 = i
      subst h
      rw [Nat.mul_div_cancel _ hb1, Nat.add_sub_cancel]
  right_inv n := rfl

theorem tsum_divisors_mul {c W : ℕ → ℝ} (hc0 : c 0 = 0)
    (hs : Summable (fun p : ℕ × ℕ => |c p.1| * |W ((p.2 + 1) * p.1)|)) :
    Summable (fun n : ℕ => c n * ∑' i : ℕ, W ((i + 1) * n)) ∧
    ∑' m : ℕ, (∑ n ∈ m.divisors, c n) * W m = ∑' n : ℕ, c n * ∑' i : ℕ, W ((i + 1) * n) := by
  set f : ℕ × ℕ → ℝ := fun p => c p.1 * W ((p.2 + 1) * p.1) with hf
  have hfs : Summable f := by
    apply Summable.of_norm
    refine hs.congr fun p => ?_
    rw [hf, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hsum : Summable (fun n : ℕ => c n * ∑' i : ℕ, W ((i + 1) * n)) := by
    refine hfs.prod.congr fun n => ?_
    rw [← tsum_mul_left]
  refine ⟨hsum, ?_⟩
  have h1 : ∑' n : ℕ, c n * ∑' i : ℕ, W ((i + 1) * n) = ∑' p : ℕ × ℕ, f p := by
    rw [hfs.tsum_prod]
    refine tsum_congr fun n => ?_
    rw [← tsum_mul_left]
  rw [h1]
  have h2 := hfs.hasSum.tsum_fiberwise (fun p : ℕ × ℕ => (p.2 + 1) * p.1)
  rw [← h2.tsum_eq]
  refine tsum_congr fun m => ?_
  by_cases hm : m = 0
  · subst hm
    rw [Nat.divisors_zero, Finset.sum_empty, zero_mul]
    symm
    convert tsum_zero with b
    have h : (b.1.2 + 1) * b.1.1 = 0 := b.2
    have h0 : b.1.1 = 0 := by
      rcases Nat.mul_eq_zero.mp h with h | h
      · omega
      · exact h
    rw [hf]
    simp only
    rw [h0, hc0, zero_mul]
  · have h3 : ∀ b : ((fun p : ℕ × ℕ => (p.2 + 1) * p.1) ⁻¹' {m}), f b.1 = c b.1.1 * W m := by
      intro b
      have h : (b.1.2 + 1) * b.1.1 = m := b.2
      rw [hf]
      simp only
      rw [h]
    rw [tsum_congr h3, tsum_mul_right]
    congr 1
    rw [← Finset.tsum_subtype m.divisors c]
    exact ((divFiberEquiv m hm).tsum_eq (fun n : {n // n ∈ m.divisors} => c n.1)).symm

theorem summable_pair {c W : ℕ → ℝ} {C u : ℝ} (hu : 0 < u) (hc : ∀ n : ℕ, |c n| ≤ (n : ℝ) ^ 2)
    (hW : ∀ m : ℕ, |W m| ≤ C / (1 + (m : ℝ) * u) ^ 4) :
    Summable (fun p : ℕ × ℕ => |c p.1| * |W ((p.2 + 1) * p.1)|) := by
  have hC : 0 ≤ C := by
    have h := hW 0
    have h1 : C / (1 + ((0 : ℕ) : ℝ) * u) ^ 4 = C := by norm_num
    rw [h1] at h
    exact le_trans (abs_nonneg _) h
  have hf : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hg : Summable (fun i : ℕ => 1 / ((i : ℝ) + 1) ^ 2) := by
    have h := (summable_nat_add_iff 1).mpr hf
    refine h.congr fun i => ?_
    push_cast
    rfl
  have hfg := (hf.mul_of_nonneg hg (fun n => by positivity) (fun i => by positivity)).mul_left
    (C / u ^ 4)
  refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) hfg
  obtain ⟨n, i⟩ := p
  simp only
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · have hc0 : |c n| = 0 := by
      have h := hc n
      rw [h0] at h ⊢
      have h' : |c 0| ≤ 0 := by simpa using h
      exact le_antisymm h' (abs_nonneg _)
    rw [hc0, zero_mul]
    positivity
  · have hn : (0 : ℝ) < n := by exact_mod_cast h0
    have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hx : 0 < ((i : ℝ) + 1) * n * u := by positivity
    have h1 : |W ((i + 1) * n)| ≤ C / (((i : ℝ) + 1) * n * u) ^ 4 := by
      refine le_trans (hW _) ?_
      apply div_le_div_of_nonneg_left hC (by positivity)
      push_cast
      apply pow_le_pow_left₀ hx.le
      linarith
    have h2 : |c n| * |W ((i + 1) * n)| ≤ (n : ℝ) ^ 2 * (C / (((i : ℝ) + 1) * n * u) ^ 4) :=
      mul_le_mul (hc n) h1 (abs_nonneg _) (by positivity)
    refine le_trans h2 ?_
    have h3 : (1 : ℝ) ≤ ((i : ℝ) + 1) ^ 2 := by
      have : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith
      nlinarith
    have e : (n : ℝ) ^ 2 * (C / (((i : ℝ) + 1) * n * u) ^ 4)
        = C / u ^ 4 * (1 / (n : ℝ) ^ 2 * (1 / ((i : ℝ) + 1) ^ 2)) * (1 / ((i : ℝ) + 1) ^ 2) := by
      field_simp
    rw [e]
    have h4 : 1 / ((i : ℝ) + 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact h3
    have h5 : 0 ≤ C / u ^ 4 * (1 / (n : ℝ) ^ 2 * (1 / ((i : ℝ) + 1) ^ 2)) := by positivity
    calc C / u ^ 4 * (1 / (n : ℝ) ^ 2 * (1 / ((i : ℝ) + 1) ^ 2)) * (1 / ((i : ℝ) + 1) ^ 2)
        ≤ C / u ^ 4 * (1 / (n : ℝ) ^ 2 * (1 / ((i : ℝ) + 1) ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left h4 h5
      _ = C / u ^ 4 * (1 / (n : ℝ) ^ 2 * (1 / ((i : ℝ) + 1) ^ 2)) := mul_one _

open scoped Classical in

def powInd (p n : ℕ) : ℝ := if ∃ a : ℕ, n = p ^ (a + 1) then 1 else 0

theorem powInd_pow (p a : ℕ) : powInd p (p ^ (a + 1)) = 1 := by
  unfold powInd
  exact if_pos ⟨a, rfl⟩

theorem powInd_of_not {p n : ℕ} (h : ¬ ∃ a : ℕ, n = p ^ (a + 1)) : powInd p n = 0 := by
  unfold powInd
  exact if_neg h

theorem abs_powInd_le {p : ℕ} (hp : 0 < p) (n : ℕ) : |powInd p n| ≤ (n : ℝ) ^ 2 := by
  by_cases h : ∃ a : ℕ, n = p ^ (a + 1)
  · obtain ⟨a, rfl⟩ := h
    rw [powInd_pow, abs_one]
    have h1 : (1 : ℝ) ≤ ((p ^ (a + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hp
    nlinarith
  · rw [powInd_of_not h, abs_zero]
    positivity

theorem pow_succ_injective {p : ℕ} (hp : 2 ≤ p) : Function.Injective (fun a : ℕ => p ^ (a + 1)) := by
  intro a b hab
  have := Nat.pow_right_injective hp hab
  omega

open scoped Classical in

theorem sum_divisors_powInd {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ∑ n ∈ m.divisors, powInd p n = (padicValNat p m : ℝ) := by
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0
    simp
  have hm : m ≠ 0 := h0.ne'
  have : Fact p.Prime := ⟨hp⟩
  unfold powInd
  rw [Finset.sum_boole, Nat.cast_inj]
  have e : m.divisors.filter (fun n => ∃ a : ℕ, n = p ^ (a + 1))
      = (Finset.range (padicValNat p m)).image (fun a : ℕ => p ^ (a + 1)) := by
    ext n
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hdvd, -⟩, a, rfl⟩
      exact ⟨a, (padicValNat_dvd_iff_le hm).mp hdvd, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨(padicValNat_dvd_iff_le hm).mpr ha, hm⟩, a, rfl⟩
  rw [e, Finset.card_image_of_injective _ (pow_succ_injective hp.two_le), Finset.card_range]

theorem min_le_telescope {x x' x'' : ℝ} (hx' : 0 < x') (h1 : 2 * x' ≤ x) (h2 : 2 * x ≤ x'') :
    min x (1 / x) ≤ 2 * (min x 1 - min x' 1) + 2 * (min (1 / x) 1 - min (1 / x'') 1) := by
  have hx : 0 < x := by linarith
  have hx'' : 0 < x'' := by linarith
  rcases le_total x 1 with h | h
  · have a1 : min x 1 = x := min_eq_left h
    have a2 : min x' 1 ≤ x / 2 := le_trans (min_le_left _ _) (by linarith)
    have a3 : min (1 / x'') 1 ≤ min (1 / x) 1 := by
      apply min_le_min _ le_rfl
      exact one_div_le_one_div_of_le hx (by linarith)
    have a4 : min x (1 / x) ≤ x := min_le_left _ _
    rw [a1]
    linarith
  · have a1 : min (1 / x) 1 = 1 / x := by
      apply min_eq_left
      rw [div_le_one hx]
      exact h
    have a2 : min (1 / x'') 1 ≤ 1 / x / 2 := by
      refine le_trans (min_le_left _ _) ?_
      rw [div_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have a3 : min x' 1 ≤ min x 1 := min_le_min (by linarith) le_rfl
    have a4 : min x (1 / x) ≤ 1 / x := min_le_right _ _
    rw [a1]
    linarith

theorem sum_range_min_le {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) (h2 : ∀ n, 2 * b n ≤ b (n + 1)) (N : ℕ) :
    ∑ i ∈ Finset.range N, min (b (i + 1)) (1 / b (i + 1)) ≤ 4 := by
  have key : ∀ N : ℕ, ∑ i ∈ Finset.range N, min (b (i + 1)) (1 / b (i + 1))
      ≤ 2 * (min (b N) 1 - min (b 0) 1) + 2 * (min (1 / b 1) 1 - min (1 / b (N + 1)) 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have h := min_le_telescope (hb N) (h2 N) (h2 (N + 1))
      linarith
  have h := key N
  have a1 : min (b N) 1 ≤ 1 := min_le_right _ _
  have a2 : 0 ≤ min (b 0) 1 := le_min (hb 0).le zero_le_one
  have a3 : min (1 / b 1) 1 ≤ 1 := min_le_right _ _
  have a4 : 0 ≤ min (1 / b (N + 1)) 1 := le_min (by have := hb (N + 1); positivity) zero_le_one
  linarith

end BHB.MT.SU
end
end Src_BHB_MainT1_SumsMAux1

section Src_BHB_MainT1_SumsM

open MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

noncomputable section

namespace BHB.MT

def Gk (w : Weight) (k : ℕ) (u : ℝ) : ℝ :=
  ∑' j : ℕ, if Nat.Coprime j k then Hsym w.h ((j : ℝ) * u) else 0

theorem inv_Xk {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) : 2 * π / ((k : ℝ) * T) = 1 / Xk T k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold Xk
  field_simp

theorem S0_eq_Gk (w : Weight) (T : ℝ) (k : ℕ) : S0 w T k = Gk w k (2 * π / ((k : ℝ) * T)) := by
  unfold S0 Gk
  refine tsum_congr fun m => ?_
  rw [Hk_eq]

theorem S0_asymp (w : Weight) : ∃ C : ℝ, ∀ T : ℝ, 0 < T → ∀ k : ℕ, 1 ≤ k →
    |S0 w T k - (φ k : ℝ) / k * w.kap1 * Xk T k| ≤ C * k := by
  obtain ⟨A, hA⟩ := smooth_sum_coprime'
  obtain ⟨CH, hH⟩ := tameBy_Hsym w
  refine ⟨|A * CH|, fun T hT k hk => ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hu : 0 < 2 * π / ((k : ℝ) * T) := by positivity
  have h := hA (Hsym w.h) CH hH k hk _ hu
  rw [kapF_Hsym] at h
  rw [S0_eq_Gk]
  unfold Gk
  have e : (φ k : ℝ) / k * w.kap1 / (2 * π / ((k : ℝ) * T)) = (φ k : ℝ) / k * w.kap1 * Xk T k := by
    unfold Xk
    field_simp
  rw [e] at h
  refine le_trans h ?_
  have hcard : ((k.divisors.card : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.card_divisors_le_self k
  calc A * CH * k.divisors.card ≤ |A * CH| * k.divisors.card :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |A * CH| * k := mul_le_mul_of_nonneg_left hcard (abs_nonneg _)

namespace SU

def Wk (w : Weight) (k : ℕ) (u : ℝ) (m : ℕ) : ℝ :=
  if Nat.Coprime m k then Hsym w.h ((m : ℝ) * u) else 0

theorem abs_Wk_le (w : Weight) {CH : ℝ} (hH : TameBy (Hsym w.h) CH) (k : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (m : ℕ) : |Wk w k u m| ≤ CH / (1 + (m : ℝ) * u) ^ 4 := by
  unfold Wk
  split_ifs
  · exact hH.abs_le (by positivity)
  · rw [abs_zero]
    have := hH.nonneg
    positivity

theorem summable_pair_Wk (w : Weight) {CH : ℝ} (hH : TameBy (Hsym w.h) CH) (k : ℕ) {u : ℝ}
    (hu : 0 < u) {c : ℕ → ℝ} (hc : ∀ n : ℕ, |c n| ≤ (n : ℝ) ^ 2) :
    Summable (fun p : ℕ × ℕ => |c p.1| * |Wk w k u ((p.2 + 1) * p.1)|) :=
  summable_pair hu hc (abs_Wk_le w hH k hu.le)

theorem one_le_one_add_sq (m : ℕ) : (1 : ℝ) ≤ 1 * (1 + (m : ℝ)) ^ 2 := by
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

theorem summable_abs_H (w : Weight) {CH : ℝ} (hH : TameBy (Hsym w.h) CH) {v : ℝ} (hv : 0 < v) :
    Summable (fun j : ℕ => |Hsym w.h ((j : ℝ) * v)|) := by
  have h := hH.summable_mul hv (a := fun _ : ℕ => (1 : ℝ)) (B := 1) (fun m => by
    rw [abs_one]
    exact one_le_one_add_sq m)
  refine h.abs.congr fun j => ?_
  rw [mul_one]

theorem summable_Gk (w : Weight) {CH : ℝ} (hH : TameBy (Hsym w.h) CH) (k : ℕ) {v : ℝ}
    (hv : 0 < v) :
    Summable (fun j : ℕ => if Nat.Coprime j k then Hsym w.h ((j : ℝ) * v) else 0) := by
  refine Summable.of_norm_bounded (summable_abs_H w hH hv) (fun j => ?_)
  split_ifs
  · rw [Real.norm_eq_abs]
  · rw [norm_zero]
    exact abs_nonneg _

theorem Gk_eq_succ (w : Weight) {CH : ℝ} (hH : TameBy (Hsym w.h) CH) (k : ℕ) {v : ℝ}
    (hv : 0 < v) :
    Gk w k v = ∑' i : ℕ, if Nat.Coprime (i + 1) k then Hsym w.h (((i : ℝ) + 1) * v) else 0 := by
  unfold Gk
  rw [(summable_Gk w hH k hv).tsum_eq_zero_add]
  have h0 : (if Nat.Coprime 0 k then Hsym w.h (((0 : ℕ) : ℝ) * v) else 0) = 0 := by
    rw [Nat.cast_zero, zero_mul, Hsym_zero]
    simp
  rw [h0, zero_add]
  refine tsum_congr fun i => ?_
  push_cast
  rfl

theorem abs_Gk_le (w : Weight) {CH : ℝ} (hH : TameBy (Hsym w.h) CH) (k : ℕ) {v : ℝ}
    (hv : 1 ≤ v) : |Gk w k v| ≤ 2 * CH / v ^ 2 := by
  have hv0 : 0 < v := by linarith
  unfold Gk
  rw [← Real.norm_eq_abs]
  refine le_trans (tsum_of_norm_bounded (summable_abs_H w hH hv0).hasSum (fun j => ?_))
    (hH.tsum_abs_le hv)
  split_ifs
  · rw [Real.norm_eq_abs]
  · rw [norm_zero]
    exact abs_nonneg _

theorem tsum_Wk_mul (w : Weight) {CH : ℝ} (hH : TameBy (Hsym w.h) CH) {k n : ℕ} (hn : 1 ≤ n)
    (hc : Nat.Coprime n k) {u : ℝ} (hu : 0 < u) :
    ∑' i : ℕ, Wk w k u ((i + 1) * n) = Gk w k ((n : ℝ) * u) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Gk_eq_succ w hH k (mul_pos hn0 hu)]
  refine tsum_congr fun i => ?_
  unfold Wk
  have e : Nat.Coprime ((i + 1) * n) k ↔ Nat.Coprime (i + 1) k := by
    rw [Nat.coprime_mul_iff_left]
    exact ⟨fun h => h.1, fun h => ⟨h, hc⟩⟩
  have e2 : (((i + 1) * n : ℕ) : ℝ) * u = ((i : ℝ) + 1) * ((n : ℝ) * u) := by
    push_cast
    ring
  rw [e2]
  exact if_congr e rfl rfl

theorem tsum_Wk_mul_of_not_coprime (w : Weight) {k n : ℕ} (hc : ¬ Nat.Coprime n k) (u : ℝ) :
    ∑' i : ℕ, Wk w k u ((i + 1) * n) = 0 := by
  have h : ∀ i : ℕ, Wk w k u ((i + 1) * n) = 0 := by
    intro i
    unfold Wk
    rw [if_neg]
    intro h
    exact hc (Nat.coprime_mul_iff_left.mp h).2
  rw [tsum_congr h, tsum_zero]

theorem scale_facts {T : ℝ} (hT : 2 * π ≤ T) {k : ℕ} (hk : 1 ≤ k) (hkT : (k : ℝ) ≤ T) :
    1 ≤ Xk T k ∧ 0 ≤ Real.log (2 * Xk T k) ∧ Real.log (2 * Xk T k) ≤ 2 * Real.log T ∧
      0 ≤ Real.log (Xk T k) ∧ Real.log (Xk T k) ≤ 2 * Real.log T := by
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hT0 : 0 < T := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hX1 : 1 ≤ Xk T k := by
    unfold Xk
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h2X : 2 * Xk T k ≤ T ^ 2 := by
    unfold Xk
    have e : 2 * ((k : ℝ) * T / (2 * π)) = (k : ℝ) * T / π := by
      field_simp
    rw [e, div_le_iff₀ hπ]
    nlinarith
  have hlog : Real.log (2 * Xk T k) ≤ 2 * Real.log T := by
    have h := Real.log_le_log (by linarith) h2X
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  have hlogX : Real.log (Xk T k) ≤ Real.log (2 * Xk T k) :=
    Real.log_le_log (by linarith) (by linarith)
  exact ⟨hX1, Real.log_nonneg (by linarith), hlog, Real.log_nonneg hX1, by linarith⟩

end SU

theorem S1_asymp (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ T →
    |S1 w T k - (φ k : ℝ) / k * Xk T k * (w.kap1 * Real.log (Xk T k) + mom1 (Hsym w.h))|
      ≤ C * k := by
  obtain ⟨A, hA⟩ := smooth_sum_log_coprime
  obtain ⟨CH, hH⟩ := tameBy_Hsym w
  refine ⟨4 * π * |A * CH|, 2 * π, fun T hT k hk hkT => ?_⟩
  have hπ := Real.pi_pos
  have hT0 : 0 < T := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨hX1, hl0, hl2, -, -⟩ := SU.scale_facts hT hk hkT
  have hX : 0 < Xk T k := Xk_pos hT0 hk
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = 2 * π / ((k : ℝ) * T) := ⟨_, rfl⟩
  have hu : 0 < u := by
    rw [hu_def]
    positivity
  have huX : u = 1 / Xk T k := by
    rw [hu_def]
    exact inv_Xk hT0 hk
  have hdu : (k : ℝ) * u ≤ 1 := by
    have e : (k : ℝ) * u = 2 * π / T := by
      rw [hu_def]
      field_simp
    rw [e, div_le_one hT0]
    exact hT
  have h := hA (Hsym w.h) CH hH k hk u hu hdu
  have hS : S1 w T k
      = ∑' j : ℕ, if Nat.Coprime j k then Hsym w.h ((j : ℝ) * u) * Real.log j else 0 := by
    unfold S1
    refine tsum_congr fun m => ?_
    rw [Hk_eq, hu_def]
  have hmain : (φ k : ℝ) / k * ((mom1 (Hsym w.h) - kapF (Hsym w.h) * Real.log u) / u)
      = (φ k : ℝ) / k * Xk T k * (w.kap1 * Real.log (Xk T k) + mom1 (Hsym w.h)) := by
    rw [kapF_Hsym, huX, Real.log_div one_ne_zero hX.ne', Real.log_one]
    field_simp
    ring
  rw [hS]
  rw [hmain] at h
  refine le_trans h ?_
  have hσ : ∑ e ∈ k.divisors, (e : ℝ) ≤ (k : ℝ) * k := by
    calc ∑ e ∈ k.divisors, (e : ℝ) ≤ ∑ _e ∈ k.divisors, (k : ℝ) :=
          Finset.sum_le_sum fun e he => by exact_mod_cast Nat.divisor_le he
      _ = (k.divisors.card : ℝ) * (k : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * k :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.card_divisors_le_self k) hk0.le
  have hσ0 : 0 ≤ ∑ e ∈ k.divisors, (e : ℝ) := Finset.sum_nonneg fun e _ => Nat.cast_nonneg e
  have h2u : 2 / u = 2 * Xk T k := by
    rw [huX]
    field_simp
  rw [h2u]
  have hlogT : Real.log T ≤ T := (Real.log_le_sub_one_of_pos hT0).trans (by linarith)
  have hlog : Real.log (2 * Xk T k) ≤ 2 * T := by linarith
  have huk : u * ((k : ℝ) * k) * (2 * T) = 4 * π * k := by
    rw [hu_def]
    field_simp
    ring
  calc A * CH * u * (∑ e ∈ k.divisors, (e : ℝ)) * Real.log (2 * Xk T k)
      = (A * CH) * (u * (∑ e ∈ k.divisors, (e : ℝ)) * Real.log (2 * Xk T k)) := by ring
    _ ≤ |A * CH| * (u * (∑ e ∈ k.divisors, (e : ℝ)) * Real.log (2 * Xk T k)) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg (mul_nonneg hu.le hσ0) hl0)
    _ ≤ |A * CH| * (u * ((k : ℝ) * k) * (2 * T)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hσ hu.le) hlog hl0
          (mul_nonneg hu.le (by positivity))
    _ = 4 * π * |A * CH| * k := by
        rw [huk]
        ring

theorem Sp_eq_tsum (w : Weight) {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) {p : ℕ} (hp : p.Prime)
    (hpk : ¬ p ∣ k) :
    Summable (fun i : ℕ => Gk w k ((p : ℝ) ^ (i + 1) * (2 * π / ((k : ℝ) * T)))) ∧
    Sp w T k p = ∑' i : ℕ, Gk w k ((p : ℝ) ^ (i + 1) * (2 * π / ((k : ℝ) * T))) := by
  obtain ⟨CH, hH⟩ := tameBy_Hsym w
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = 2 * π / ((k : ℝ) * T) := ⟨_, rfl⟩
  have hu : 0 < u := by
    rw [hu_def]
    positivity
  rw [← hu_def]
  have hc0 : SU.powInd p 0 = 0 := by
    apply SU.powInd_of_not
    rintro ⟨a, ha⟩
    exact (pow_pos hp.pos (a + 1)).ne ha
  obtain ⟨hsum, heq⟩ := SU.tsum_divisors_mul hc0
    (SU.summable_pair_Wk w hH k hu (SU.abs_powInd_le hp.pos))
  have hinj := SU.pow_succ_injective hp.two_le
  have hpc : ∀ a : ℕ, Nat.Coprime (p ^ (a + 1)) k := fun a =>
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpk)
  have hterm : ∀ a : ℕ,
      SU.powInd p (p ^ (a + 1)) * ∑' i : ℕ, SU.Wk w k u ((i + 1) * p ^ (a + 1))
        = Gk w k ((p : ℝ) ^ (a + 1) * u) := by
    intro a
    rw [SU.powInd_pow, one_mul, SU.tsum_Wk_mul w hH (Nat.one_le_pow _ _ hp.pos) (hpc a) hu]
    push_cast
    rfl
  constructor
  · exact (hsum.comp_injective hinj).congr hterm
  · have h1 : Sp w T k p = ∑' m : ℕ, (∑ n ∈ m.divisors, SU.powInd p n) * SU.Wk w k u m := by
      unfold Sp
      refine tsum_congr fun m => ?_
      rw [SU.sum_divisors_powInd hp m]
      unfold SU.Wk
      rw [Hk_eq, hu_def]
      split_ifs
      · ring
      · ring
    rw [h1, heq, ← tsum_congr hterm]
    refine (hinj.tsum_eq (f := fun n : ℕ =>
      SU.powInd p n * ∑' i : ℕ, SU.Wk w k u ((i + 1) * n)) ?_).symm
    intro n hn
    rw [Function.mem_support] at hn
    by_contra hr
    apply hn
    have h0 : SU.powInd p n = 0 := by
      apply SU.powInd_of_not
      rintro ⟨a, rfl⟩
      exact hr ⟨a, rfl⟩
    rw [h0, zero_mul]

theorem tsum_min_geometric_le {a : ℝ} (ha : 0 < a) {p : ℕ} (hp : 2 ≤ p) :
    Summable (fun i : ℕ => min (a * (p : ℝ) ^ (i + 1)) (1 / (a * (p : ℝ) ^ (i + 1)))) ∧
    ∑' i : ℕ, min (a * (p : ℝ) ^ (i + 1)) (1 / (a * (p : ℝ) ^ (i + 1))) ≤ 4 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hbpos : ∀ n : ℕ, 0 < a * (p : ℝ) ^ n := fun n => by positivity
  have hb2 : ∀ n : ℕ, 2 * (a * (p : ℝ) ^ n) ≤ a * (p : ℝ) ^ (n + 1) := by
    intro n
    rw [pow_succ]
    have := hbpos n
    nlinarith
  have hpart := SU.sum_range_min_le (b := fun n : ℕ => a * (p : ℝ) ^ n) hbpos hb2
  have hnn : ∀ i : ℕ, 0 ≤ min (a * (p : ℝ) ^ (i + 1)) (1 / (a * (p : ℝ) ^ (i + 1))) := fun i =>
    le_min (by positivity) (by positivity)
  exact ⟨summable_of_sum_range_le hnn hpart, Real.tsum_le_of_sum_range_le hnn hpart⟩

theorem Sp_asymp (w : Weight) : ∃ C : ℝ, ∀ T : ℝ, 0 < T → ∀ k : ℕ, 1 ≤ k → ∀ p : ℕ, p.Prime →
    ¬ p ∣ k → |Sp w T k p - (φ k : ℝ) / k * w.kap1 * Xk T k / ((p : ℝ) - 1)| ≤ C * k := by
  obtain ⟨A, hA⟩ := smooth_sum_coprime
  obtain ⟨CH, hH⟩ := tameBy_Hsym w
  refine ⟨4 * |A * CH|, fun T hT k hk p hp hpk => ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  obtain ⟨hsum, heq⟩ := Sp_eq_tsum w hT hk hp hpk
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = 2 * π / ((k : ℝ) * T) := ⟨_, rfl⟩
  have hu : 0 < u := by
    rw [hu_def]
    positivity
  rw [← hu_def] at hsum heq
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (φ k : ℝ) / k * w.kap1 * Xk T k := ⟨_, rfl⟩
  rw [← hM]

  have hgeo : HasSum (fun i : ℕ => M / p * (1 / (p : ℝ)) ^ i) (M / ((p : ℝ) - 1)) := by
    have hr0 : (0 : ℝ) ≤ 1 / p := by positivity
    have hr1 : (1 : ℝ) / p < 1 := by
      rw [div_lt_one hp0]
      linarith
    have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (M / p)
    have e : M / p * (1 - 1 / (p : ℝ))⁻¹ = M / ((p : ℝ) - 1) := by
      have h1 : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / p := by
        field_simp
      rw [h1, inv_div]
      field_simp
    rw [e] at h
    exact h
  have hmain : ∀ i : ℕ, (φ k : ℝ) / k * kapF (Hsym w.h) / ((p : ℝ) ^ (i + 1) * u)
      = M / p * (1 / (p : ℝ)) ^ i := by
    intro i
    rw [kapF_Hsym, hM, hu_def]
    unfold Xk
    rw [one_div, inv_pow, pow_succ]
    field_simp

  have hge : ∀ e ∈ k.divisors,
      Summable (fun i : ℕ => min ((e : ℝ) * u * (p : ℝ) ^ (i + 1))
        (1 / ((e : ℝ) * u * (p : ℝ) ^ (i + 1)))) ∧
      ∑' i : ℕ, min ((e : ℝ) * u * (p : ℝ) ^ (i + 1)) (1 / ((e : ℝ) * u * (p : ℝ) ^ (i + 1)))
        ≤ 4 := by
    intro e he
    have he0 : (0 : ℝ) < e := by exact_mod_cast Nat.pos_of_mem_divisors he
    exact tsum_min_geometric_le (mul_pos he0 hu) hp.two_le
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun i : ℕ => |A * CH| * ∑ e ∈ k.divisors,
      min ((e : ℝ) * u * (p : ℝ) ^ (i + 1)) (1 / ((e : ℝ) * u * (p : ℝ) ^ (i + 1))) := ⟨_, rfl⟩
  have hgs : Summable g := by
    rw [hg]
    exact (summable_sum fun e he => (hge e he).1).mul_left _
  have hgt : ∑' i : ℕ, g i ≤ 4 * |A * CH| * k := by
    rw [hg, tsum_mul_left, Summable.tsum_finsetSum (fun e he => (hge e he).1)]
    calc |A * CH| * ∑ e ∈ k.divisors, ∑' i : ℕ, min ((e : ℝ) * u * (p : ℝ) ^ (i + 1))
            (1 / ((e : ℝ) * u * (p : ℝ) ^ (i + 1)))
        ≤ |A * CH| * ∑ _e ∈ k.divisors, (4 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e he => (hge e he).2) (abs_nonneg _)
      _ = |A * CH| * ((k.divisors.card : ℝ) * 4) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ |A * CH| * ((k : ℝ) * 4) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.card_divisors_le_self k)
            (by norm_num)
      _ = 4 * |A * CH| * k := by ring
  have hterm : ∀ i : ℕ,
      ‖Gk w k ((p : ℝ) ^ (i + 1) * u) - M / p * (1 / (p : ℝ)) ^ i‖ ≤ g i := by
    intro i
    have hui : 0 < (p : ℝ) ^ (i + 1) * u := by positivity
    have h := hA (Hsym w.h) CH hH k hk _ hui
    rw [hmain i] at h
    rw [Real.norm_eq_abs]
    unfold Gk
    refine le_trans h ?_
    have hnn : 0 ≤ ∑ e ∈ k.divisors, min ((e : ℝ) * ((p : ℝ) ^ (i + 1) * u))
        (1 / ((e : ℝ) * ((p : ℝ) ^ (i + 1) * u))) := Finset.sum_nonneg fun e he => by
      have he0 : (0 : ℝ) < e := by exact_mod_cast Nat.pos_of_mem_divisors he
      exact le_min (by positivity) (by positivity)
    have e1 : ∑ e ∈ k.divisors, min ((e : ℝ) * ((p : ℝ) ^ (i + 1) * u))
          (1 / ((e : ℝ) * ((p : ℝ) ^ (i + 1) * u)))
        = ∑ e ∈ k.divisors, min ((e : ℝ) * u * (p : ℝ) ^ (i + 1))
          (1 / ((e : ℝ) * u * (p : ℝ) ^ (i + 1))) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [show (e : ℝ) * ((p : ℝ) ^ (i + 1) * u) = (e : ℝ) * u * (p : ℝ) ^ (i + 1) by ring]
    rw [hg]
    simp only
    rw [← e1]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) hnn
  have hdiff : Sp w T k p - M / ((p : ℝ) - 1)
      = ∑' i : ℕ, (Gk w k ((p : ℝ) ^ (i + 1) * u) - M / p * (1 / (p : ℝ)) ^ i) := by
    rw [hsum.tsum_sub hgeo.summable, ← heq, hgeo.tsum_eq]
  rw [hdiff, ← Real.norm_eq_abs]
  exact le_trans (tsum_of_norm_bounded hgs.hasSum hterm) hgt

theorem S2_eq_tsum (w : Weight) {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun n : ℕ => if Nat.Coprime n k
      then Λ n * Real.log n * Gk w k ((n : ℝ) * (2 * π / ((k : ℝ) * T))) else 0) ∧
    S2 w T k = ∑' n : ℕ, if Nat.Coprime n k
      then Λ n * Real.log n * Gk w k ((n : ℝ) * (2 * π / ((k : ℝ) * T))) else 0 := by
  obtain ⟨CH, hH⟩ := tameBy_Hsym w
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = 2 * π / ((k : ℝ) * T) := ⟨_, rfl⟩
  have hu : 0 < u := by
    rw [hu_def]
    positivity
  rw [← hu_def]
  obtain ⟨c, hc_def⟩ : ∃ c : ℕ → ℝ, c = fun n : ℕ => Λ n * Real.log n := ⟨_, rfl⟩
  have hcn : ∀ n : ℕ, c n = Λ n * Real.log n := fun n => by rw [hc_def]
  have hc0 : c 0 = 0 := by
    rw [hcn]
    simp
  have hcb : ∀ n : ℕ, |c n| ≤ (n : ℝ) ^ 2 := by
    intro n
    have h1 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have h2 : (Λ n : ℝ) ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
    have h3 : Real.log n ≤ n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        simp
      · have h4 : (0 : ℝ) < n := by exact_mod_cast h0
        linarith [Real.log_le_sub_one_of_pos h4]
    rw [hcn, abs_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg h1)]
    calc Λ n * Real.log n ≤ Real.log n * Real.log n := mul_le_mul_of_nonneg_right h2 h1
      _ ≤ (n : ℝ) * n := mul_le_mul h3 h3 h1 (Nat.cast_nonneg n)
      _ = (n : ℝ) ^ 2 := by ring
  obtain ⟨hsum, heq⟩ := SU.tsum_divisors_mul hc0 (SU.summable_pair_Wk w hH k hu hcb)
  have hterm : ∀ n : ℕ, c n * ∑' i : ℕ, SU.Wk w k u ((i + 1) * n)
      = if Nat.Coprime n k then Λ n * Real.log n * Gk w k ((n : ℝ) * u) else 0 := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      rw [hc0, zero_mul]
      simp
    · by_cases hc : Nat.Coprime n k
      · rw [if_pos hc, SU.tsum_Wk_mul w hH h0 hc hu, hcn]
      · rw [if_neg hc, SU.tsum_Wk_mul_of_not_coprime w hc u, mul_zero]
  constructor
  · exact hsum.congr hterm
  · have h1 : S2 w T k = ∑' m : ℕ, (∑ n ∈ m.divisors, c n) * SU.Wk w k u m := by
      unfold S2
      refine tsum_congr fun m => ?_
      unfold SU.Wk kap2
      rw [Hk_eq, hu_def, Finset.sum_congr rfl fun n _ => hcn n]
      split_ifs
      · ring
      · ring
    rw [h1, heq]
    exact tsum_congr hterm

theorem S2_head (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ T →
    |∑ n ∈ (Finset.Icc 1 ⌊Xk T k⌋₊).filter (fun n => Nat.Coprime n k),
        Λ n * Real.log n * Gk w k ((n : ℝ) * (2 * π / ((k : ℝ) * T)))
      - (φ k : ℝ) / k * w.kap1 * Xk T k * Real.log (Xk T k) ^ 2 / 2|
      ≤ C * Xk T k * Real.log T * s1 k := by
  obtain ⟨A, hA⟩ := smooth_sum_coprime
  obtain ⟨CH, hH⟩ := tameBy_Hsym w
  obtain ⟨A₁, hA₁⟩ := sum_vonMangoldt_log_div_coprime
  obtain ⟨A₂, hA₂⟩ := sum_vonMangoldt_log_min_le
  refine ⟨2 * |A * CH| * |A₂| + 4 * |w.kap1| * |A₁|, max (2 * π) (Real.exp 1),
    fun T hT k hk hkT => ?_⟩
  have hT2 : 2 * π ≤ T := le_trans (le_max_left _ _) hT
  have hTe : Real.exp 1 ≤ T := le_trans (le_max_right _ _) hT
  have hπ := Real.pi_pos
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hTe
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hX1, hl0, hl2, hlX0, hlX2⟩ := SU.scale_facts hT2 hk hkT
  have hX : 0 < Xk T k := Xk_pos hT0 hk
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = 2 * π / ((k : ℝ) * T) := ⟨_, rfl⟩
  have hu : 0 < u := by
    rw [hu_def]
    positivity
  have huX : u = 1 / Xk T k := by
    rw [hu_def]
    exact inv_Xk hT0 hk
  rw [← hu_def]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (φ k : ℝ) / k * w.kap1 * Xk T k := ⟨_, rfl⟩
  rw [← hM]
  have hs1 : 1 ≤ s1 k := one_le_s1 hk
  have hXL : 0 ≤ Xk T k * Real.log T := mul_nonneg hX.le (by linarith)

  obtain ⟨mm, hmm⟩ : ∃ mm : ℕ → ℕ → ℝ, mm = fun n e : ℕ =>
      min ((n : ℝ) / (Xk T k / e)) (Xk T k / e / n) := ⟨_, rfl⟩
  have hmm0 : ∀ n e : ℕ, 0 ≤ mm n e := by
    intro n e
    rw [hmm]
    exact le_min (by positivity) (by positivity)
  have hΛ0 : ∀ n : ℕ, 0 ≤ Λ n * Real.log n := fun n =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_natCast_nonneg n)

  have hGn : ∀ n : ℕ, 1 ≤ n →
      |Gk w k ((n : ℝ) * u) - M / n| ≤ |A * CH| * ∑ e ∈ k.divisors, mm n e := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h := hA (Hsym w.h) CH hH k hk _ (mul_pos hn0 hu)
    have e1 : (φ k : ℝ) / k * kapF (Hsym w.h) / ((n : ℝ) * u) = M / n := by
      rw [kapF_Hsym, hM, huX]
      field_simp
    have e2 : ∑ e ∈ k.divisors, min ((e : ℝ) * ((n : ℝ) * u)) (1 / ((e : ℝ) * ((n : ℝ) * u)))
        = ∑ e ∈ k.divisors, mm n e := by
      refine Finset.sum_congr rfl fun e he => ?_
      have he0 : (0 : ℝ) < e := by exact_mod_cast Nat.pos_of_mem_divisors he
      rw [hmm]
      simp only
      congr 1
      · rw [huX]
        field_simp
      · rw [huX]
        field_simp
    rw [e1, e2] at h
    unfold Gk
    refine le_trans h ?_
    exact mul_le_mul_of_nonneg_right (le_abs_self _)
      (Finset.sum_nonneg fun e _ => hmm0 n e)
  obtain ⟨I, hI⟩ : ∃ I : Finset ℕ, I = Finset.Icc 1 ⌊Xk T k⌋₊ := ⟨_, rfl⟩
  rw [← hI]
  have hI1 : ∀ n ∈ I.filter (fun n => Nat.Coprime n k), 1 ≤ n := by
    intro n hn
    rw [hI, Finset.mem_filter, Finset.mem_Icc] at hn
    exact hn.1.1

  have hsplit : ∑ n ∈ I.filter (fun n => Nat.Coprime n k),
        Λ n * Real.log n * Gk w k ((n : ℝ) * u) - M * Real.log (Xk T k) ^ 2 / 2
      = ∑ n ∈ I.filter (fun n => Nat.Coprime n k),
          Λ n * Real.log n * (Gk w k ((n : ℝ) * u) - M / n)
        + M * (∑ n ∈ I.filter (fun n => Nat.Coprime n k), Λ n * Real.log n / n
          - Real.log (Xk T k) ^ 2 / 2) := by
    have h1 : ∑ n ∈ I.filter (fun n => Nat.Coprime n k),
          Λ n * Real.log n * (Gk w k ((n : ℝ) * u) - M / n)
        = ∑ n ∈ I.filter (fun n => Nat.Coprime n k), Λ n * Real.log n * Gk w k ((n : ℝ) * u)
          - M * ∑ n ∈ I.filter (fun n => Nat.Coprime n k), Λ n * Real.log n / n := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    rw [h1]
    ring
  rw [hsplit]

  have hfirst : |∑ n ∈ I.filter (fun n => Nat.Coprime n k),
        Λ n * Real.log n * (Gk w k ((n : ℝ) * u) - M / n)|
      ≤ 2 * |A * CH| * |A₂| * (Xk T k * Real.log T * s1 k) := by
    have hpere : ∀ e ∈ k.divisors, ∑ n ∈ I, Λ n * Real.log n * mm n e
        ≤ |A₂| * (Xk T k * (2 * Real.log T) * ((1 + Real.log e) / e)) := by
      intro e he
      have he0 : (0 : ℝ) < e := by exact_mod_cast Nat.pos_of_mem_divisors he
      have he1 : (1 : ℝ) ≤ e := by exact_mod_cast Nat.pos_of_mem_divisors he
      have hek : (e : ℝ) ≤ k := by exact_mod_cast Nat.divisor_le he
      have hY1 : 1 ≤ Xk T k / e := by
        rw [le_div_iff₀ he0, one_mul]
        refine le_trans hek ?_
        unfold Xk
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have hYX : Xk T k / e ≤ Xk T k := div_le_self hX.le he1
      have h := hA₂ (Xk T k / e) (Xk T k) hY1 hYX
      rw [div_div_cancel₀ hX.ne'] at h
      have hle0 : 0 ≤ Real.log e := Real.log_nonneg he1
      rw [hI, hmm]
      refine le_trans h ?_
      have e3 : A₂ * (Xk T k / e) * Real.log (2 * Xk T k) * (1 + Real.log e)
          = A₂ * (Xk T k * Real.log (2 * Xk T k) * ((1 + Real.log e) / e)) := by
        field_simp
      rw [e3]
      have hq : 0 ≤ (1 + Real.log e) / (e : ℝ) := div_nonneg (by linarith) he0.le
      calc A₂ * (Xk T k * Real.log (2 * Xk T k) * ((1 + Real.log e) / e))
          ≤ |A₂| * (Xk T k * Real.log (2 * Xk T k) * ((1 + Real.log e) / e)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _)
              (mul_nonneg (mul_nonneg hX.le hl0) hq)
        _ ≤ |A₂| * (Xk T k * (2 * Real.log T) * ((1 + Real.log e) / e)) := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl2 hX.le) hq
    calc |∑ n ∈ I.filter (fun n => Nat.Coprime n k),
            Λ n * Real.log n * (Gk w k ((n : ℝ) * u) - M / n)|
        ≤ ∑ n ∈ I.filter (fun n => Nat.Coprime n k),
            |Λ n * Real.log n * (Gk w k ((n : ℝ) * u) - M / n)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ I.filter (fun n => Nat.Coprime n k),
            Λ n * Real.log n * (|A * CH| * ∑ e ∈ k.divisors, mm n e) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [abs_mul, abs_of_nonneg (hΛ0 n)]
          exact mul_le_mul_of_nonneg_left (hGn n (hI1 n hn)) (hΛ0 n)
      _ ≤ ∑ n ∈ I, Λ n * Real.log n * (|A * CH| * ∑ e ∈ k.divisors, mm n e) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
          intro n _ _
          exact mul_nonneg (hΛ0 n)
            (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun e _ => hmm0 n e))
      _ = ∑ n ∈ I, ∑ e ∈ k.divisors, |A * CH| * (Λ n * Real.log n * mm n e) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          ring
      _ = ∑ e ∈ k.divisors, ∑ n ∈ I, |A * CH| * (Λ n * Real.log n * mm n e) := Finset.sum_comm
      _ = |A * CH| * ∑ e ∈ k.divisors, ∑ n ∈ I, Λ n * Real.log n * mm n e := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.mul_sum]
      _ ≤ |A * CH| * ∑ e ∈ k.divisors,
            |A₂| * (Xk T k * (2 * Real.log T) * ((1 + Real.log e) / e)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpere) (abs_nonneg _)
      _ = 2 * |A * CH| * |A₂| * (Xk T k * Real.log T * s1 k) := by
          unfold s1
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          ring

  have hsecond : |M * (∑ n ∈ I.filter (fun n => Nat.Coprime n k), Λ n * Real.log n / n
        - Real.log (Xk T k) ^ 2 / 2)|
      ≤ 4 * |w.kap1| * |A₁| * (Xk T k * Real.log T * s1 k) := by
    have h := hA₁ k hk (Xk T k) hX1
    rw [← hI] at h
    have hMle : |M| ≤ |w.kap1| * Xk T k := by
      have hφ0 : (0 : ℝ) ≤ (φ k : ℝ) / k := by positivity
      have hφ1 : (φ k : ℝ) / k ≤ 1 := by
        rw [div_le_one hk0]
        exact_mod_cast Nat.totient_le k
      rw [hM, abs_mul, abs_mul, abs_of_nonneg hφ0, abs_of_pos hX]
      have : (φ k : ℝ) / k * |w.kap1| ≤ 1 * |w.kap1| :=
        mul_le_mul_of_nonneg_right hφ1 (abs_nonneg _)
      rw [one_mul] at this
      exact mul_le_mul_of_nonneg_right this hX.le
    have hlk0 : 0 ≤ Real.log k := Real.log_nonneg hk1
    have hlk : Real.log k ≤ Real.log T := Real.log_le_log hk0 hkT
    have hB : A₁ * (1 + Real.log (Xk T k) + Real.log k) ≤ |A₁| * (4 * Real.log T) :=
      mul_le_mul (le_abs_self _) (by linarith) (by linarith) (abs_nonneg _)
    rw [abs_mul]
    calc |M| * |∑ n ∈ I.filter (fun n => Nat.Coprime n k), Λ n * Real.log n / n
            - Real.log (Xk T k) ^ 2 / 2|
        ≤ (|w.kap1| * Xk T k) * (|A₁| * (4 * Real.log T)) :=
          mul_le_mul hMle (h.trans hB) (abs_nonneg _) (mul_nonneg (abs_nonneg _) hX.le)
      _ = 4 * |w.kap1| * |A₁| * (Xk T k * Real.log T) := by ring
      _ ≤ 4 * |w.kap1| * |A₁| * (Xk T k * Real.log T * s1 k) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have := mul_le_mul_of_nonneg_left hs1 hXL
          rw [mul_one] at this
          exact this
  refine le_trans (abs_add_le _ _) ?_
  have e : (2 * |A * CH| * |A₂| + 4 * |w.kap1| * |A₁|) * Xk T k * Real.log T * s1 k
      = 2 * |A * CH| * |A₂| * (Xk T k * Real.log T * s1 k)
        + 4 * |w.kap1| * |A₁| * (Xk T k * Real.log T * s1 k) := by ring
  rw [e]
  exact add_le_add hfirst hsecond

theorem S2_tail (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ T →
    |∑' n : ℕ, if Xk T k < (n : ℝ) ∧ Nat.Coprime n k
        then Λ n * Real.log n * Gk w k ((n : ℝ) * (2 * π / ((k : ℝ) * T))) else 0|
      ≤ C * Xk T k * Real.log T := by
  obtain ⟨A, hA⟩ := sum_vonMangoldt_log_tail_le
  obtain ⟨CH, hH⟩ := tameBy_Hsym w
  have hCH := hH.nonneg
  refine ⟨4 * CH * |A|, 2 * π, fun T hT k hk hkT => ?_⟩
  have hπ := Real.pi_pos
  have hT0 : 0 < T := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨hX1, hl0, hl2, -, -⟩ := SU.scale_facts hT hk hkT
  have hX : 0 < Xk T k := Xk_pos hT0 hk
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = 2 * π / ((k : ℝ) * T) := ⟨_, rfl⟩
  have huX : u = 1 / Xk T k := by
    rw [hu_def]
    exact inv_Xk hT0 hk
  rw [← hu_def]
  obtain ⟨hs, hle⟩ := hA (Xk T k) hX1
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun n : ℕ => 2 * CH * Xk T k ^ 2
      * (if Xk T k < (n : ℝ) then Λ n * Real.log n / (n : ℝ) ^ 2 else 0) := ⟨_, rfl⟩
  have hgs : Summable g := by
    rw [hg]
    exact hs.mul_left _
  have hterm : ∀ n : ℕ, ‖(if Xk T k < (n : ℝ) ∧ Nat.Coprime n k
      then Λ n * Real.log n * Gk w k ((n : ℝ) * u) else 0)‖ ≤ g n := by
    intro n
    rw [Real.norm_eq_abs, hg]
    simp only
    by_cases hn : Xk T k < (n : ℝ)
    · rw [if_pos hn]
      have hn0 : (0 : ℝ) < n := lt_trans hX hn
      have hnn : 0 ≤ Λ n * Real.log n :=
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_natCast_nonneg n)
      have hv : 1 ≤ (n : ℝ) * u := by
        rw [huX, mul_one_div, one_le_div hX]
        exact hn.le
      have hG := SU.abs_Gk_le w hH k hv
      have hb : |Λ n * Real.log n * Gk w k ((n : ℝ) * u)|
          ≤ Λ n * Real.log n * (2 * CH / ((n : ℝ) * u) ^ 2) := by
        rw [abs_mul, abs_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_left hG hnn
      have e : Λ n * Real.log n * (2 * CH / ((n : ℝ) * u) ^ 2)
          = 2 * CH * Xk T k ^ 2 * (Λ n * Real.log n / (n : ℝ) ^ 2) := by
        rw [huX]
        field_simp
      by_cases hc : Nat.Coprime n k
      · rw [if_pos ⟨hn, hc⟩]
        exact hb.trans e.le
      · rw [if_neg (fun h => hc h.2), abs_zero]
        exact mul_nonneg (by positivity) (div_nonneg hnn (by positivity))
    · rw [if_neg hn, if_neg (fun h => hn h.1), abs_zero, mul_zero]
  have h1 := tsum_of_norm_bounded hgs.hasSum hterm
  rw [Real.norm_eq_abs] at h1
  refine le_trans h1 ?_
  rw [hg, tsum_mul_left]
  calc 2 * CH * Xk T k ^ 2
        * ∑' n : ℕ, (if Xk T k < (n : ℝ) then Λ n * Real.log n / (n : ℝ) ^ 2 else 0)
      ≤ 2 * CH * Xk T k ^ 2 * (A * Real.log (2 * Xk T k) / Xk T k) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 2 * CH * Xk T k * (A * Real.log (2 * Xk T k)) := by
        field_simp
    _ ≤ 2 * CH * Xk T k * (|A| * (2 * Real.log T)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul (le_abs_self A) hl2 hl0 (abs_nonneg A)
    _ = 4 * CH * |A| * Xk T k * Real.log T := by ring

theorem S2_asymp (w : Weight) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ T →
    |S2 w T k - (φ k : ℝ) / k * w.kap1 * Xk T k * Real.log (Xk T k) ^ 2 / 2|
      ≤ C * Xk T k * Real.log T * s1 k := by
  obtain ⟨C₁, T₁, h1⟩ := S2_head w
  obtain ⟨C₂, T₂, h2⟩ := S2_tail w
  refine ⟨C₁ + |C₂|, max (max T₁ T₂) (Real.exp 1), fun T hT k hk hkT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hTe : Real.exp 1 ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe
  have hL : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hTe
  have hX : 0 < Xk T k := Xk_pos hT0 hk
  have a1 := h1 T hT1 k hk hkT
  have a2 := h2 T hT2 k hk hkT
  obtain ⟨hsum, heq⟩ := S2_eq_tsum w hT0 hk
  set a : ℕ → ℝ := fun n =>
    Λ n * Real.log n * Gk w k ((n : ℝ) * (2 * π / ((k : ℝ) * T))) with ha
  set s : Finset ℕ := (Finset.Icc 1 ⌊Xk T k⌋₊).filter (fun n => Nat.Coprime n k) with hs
  have hpt : ∀ n : ℕ, (if Nat.Coprime n k then a n else 0)
      = (if n ∈ s then a n else 0) + (if Xk T k < (n : ℝ) ∧ Nat.Coprime n k then a n else 0) := by
    intro n
    by_cases hc : Nat.Coprime n k
    · by_cases hn : Xk T k < (n : ℝ)
      · have hns : n ∉ s := by
          rw [hs, Finset.mem_filter, Finset.mem_Icc]
          rintro ⟨⟨_, h⟩, _⟩
          have := (Nat.le_floor_iff hX.le).mp h
          linarith
        rw [if_pos hc, if_neg hns, if_pos ⟨hn, hc⟩, zero_add]
      · rcases Nat.eq_zero_or_pos n with h0 | h0
        · have ha0 : a n = 0 := by
            rw [ha, h0]
            simp
          simp [ha0]
        · have hns : n ∈ s := by
            rw [hs, Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨h0, (Nat.le_floor_iff hX.le).mpr (not_lt.mp hn)⟩, hc⟩
          have hn' : ¬ (Xk T k < (n : ℝ) ∧ Nat.Coprime n k) := fun h => hn h.1
          rw [if_pos hc, if_pos hns, if_neg hn', add_zero]
    · have hns : n ∉ s := by
        rw [hs, Finset.mem_filter]
        exact fun h => hc h.2
      have hn' : ¬ (Xk T k < (n : ℝ) ∧ Nat.Coprime n k) := fun h => hc h.2
      rw [if_neg hc, if_neg hns, if_neg hn', add_zero]
  have hs1 : Summable (fun n : ℕ => if n ∈ s then a n else 0) :=
    summable_of_ne_finset_zero (s := s) (fun n hn => if_neg hn)
  have hs2 : Summable (fun n : ℕ => if Xk T k < (n : ℝ) ∧ Nat.Coprime n k then a n else 0) := by
    have := hsum.sub hs1
    refine this.congr fun n => ?_
    rw [hpt n]
    ring
  have hsplit : S2 w T k = ∑ n ∈ s, a n
      + ∑' n : ℕ, if Xk T k < (n : ℝ) ∧ Nat.Coprime n k then a n else 0 := by
    rw [heq, tsum_congr hpt, hs1.tsum_add hs2, tsum_eq_sum (s := s) (fun n hn => if_neg hn)]
    congr 1
    exact Finset.sum_congr rfl fun n hn => if_pos hn
  rw [hsplit]
  have hs1k : 1 ≤ s1 k := one_le_s1 hk
  have hXL : 0 ≤ Xk T k * Real.log T := mul_nonneg hX.le (by linarith)
  have a2' : |∑' n : ℕ, if Xk T k < (n : ℝ) ∧ Nat.Coprime n k then a n else 0|
      ≤ |C₂| * Xk T k * Real.log T * s1 k := by
    calc |∑' n : ℕ, if Xk T k < (n : ℝ) ∧ Nat.Coprime n k then a n else 0|
        ≤ C₂ * Xk T k * Real.log T := a2
      _ = C₂ * (Xk T k * Real.log T) := by ring
      _ ≤ |C₂| * (Xk T k * Real.log T) := mul_le_mul_of_nonneg_right (le_abs_self _) hXL
      _ ≤ |C₂| * (Xk T k * Real.log T) * s1 k := by
          have h0 : 0 ≤ |C₂| * (Xk T k * Real.log T) := mul_nonneg (abs_nonneg _) hXL
          have := mul_le_mul_of_nonneg_left hs1k h0
          rw [mul_one] at this
          exact this
      _ = |C₂| * Xk T k * Real.log T * s1 k := by ring
  have e : ∑ n ∈ s, a n + (∑' n : ℕ, if Xk T k < (n : ℝ) ∧ Nat.Coprime n k then a n else 0)
        - (φ k : ℝ) / k * w.kap1 * Xk T k * Real.log (Xk T k) ^ 2 / 2
      = (∑ n ∈ s, a n - (φ k : ℝ) / k * w.kap1 * Xk T k * Real.log (Xk T k) ^ 2 / 2)
        + ∑' n : ℕ, if Xk T k < (n : ℝ) ∧ Nat.Coprime n k then a n else 0 := by ring
  rw [e]
  refine le_trans (abs_add_le _ _) ?_
  have : (C₁ + |C₂|) * Xk T k * Real.log T * s1 k
      = C₁ * Xk T k * Real.log T * s1 k + |C₂| * Xk T k * Real.log T * s1 k := by ring
  rw [this]
  exact add_le_add a1 a2'

end BHB.MT
end
end Src_BHB_MainT1_SumsM

section Src_BHB_MainT1_PerKAux1

open MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

noncomputable section

namespace BHB.MT.PK

theorem abs_mul_le_mul {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) (le_trans (abs_nonneg _) ha)

def T0 (θ : ℝ) : ℝ := max (Real.exp (1 / θ)) (2 * π)

structure Setup (θ T : ℝ) (k : ℕ) : Prop where
  hT0 : 0 < T
  hT1 : 1 ≤ T
  hk1 : 1 ≤ k
  hL1 : 1 ≤ Real.log T
  hly : Real.log (ymol θ T) = θ * Real.log T
  hly1 : 1 ≤ Real.log (ymol θ T)
  hlyL : Real.log (ymol θ T) ≤ Real.log T
  hy2 : 2 ≤ ymol θ T
  hky : (k : ℝ) ≤ ymol θ T
  hkT : (k : ℝ) ≤ T
  hv0 : 0 ≤ Real.log k
  hv1 : Real.log k ≤ Real.log (ymol θ T)
  hx0 : 0 ≤ xk θ T k
  hx1 : xk θ T k ≤ 1
  hL0 : 0 ≤ L0 T
  hL0L : L0 T ≤ Real.log T
  hX : 0 < Xk T k
  hkX : (k : ℝ) ≤ Xk T k
  hkLX : (k : ℝ) * Real.log T ≤ 7 * Xk T k
  hr0 : 0 ≤ ((k : ℝ) / ymol θ T) ^ (1 / 32 : ℝ)
  hr1 : ((k : ℝ) / ymol θ T) ^ (1 / 32 : ℝ) ≤ 1
  hN : 1 ≤ (k : ℝ) / φ k
  hn0 : 0 < (φ k : ℝ) / k
  hn1 : (φ k : ℝ) / k ≤ 1
  hnN : (φ k : ℝ) / k * ((k : ℝ) / φ k) = 1
  hF : 1 ≤ mobiusF (1 / 32) k
  hs : 1 ≤ s1 k

theorem setup {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {T : ℝ} (hT : T0 θ ≤ T) {k : ℕ}
    (hk : k ∈ Krange θ T) : Setup θ T k := by
  have hTe : Real.exp (1 / θ) ≤ T := le_trans (le_max_left _ _) hT
  have hTpi : 2 * π ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe
  have hθinv : 1 ≤ 1 / θ := by
    rw [le_div_iff₀ hθ]
    linarith
  have hL1' : 1 / θ ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hTe
  have hL1 : 1 ≤ Real.log T := le_trans hθinv hL1'
  have hLT : Real.log T ≤ T := by
    have := Real.log_le_sub_one_of_pos hT0
    linarith
  have hT1 : 1 ≤ T := le_trans hL1 hLT
  have hly : Real.log (ymol θ T) = θ * Real.log T := log_ymol hT0 θ
  have hly1 : 1 ≤ Real.log (ymol θ T) := by
    rw [hly]
    calc (1 : ℝ) = θ * (1 / θ) := by field_simp
      _ ≤ θ * Real.log T := mul_le_mul_of_nonneg_left hL1' hθ.le
  have hlyL : Real.log (ymol θ T) ≤ Real.log T := by
    rw [hly]
    nlinarith
  have hy0 : 0 < ymol θ T := ymol_pos hT0 θ
  have hy2 : 2 ≤ ymol θ T := by
    have := Real.log_le_sub_one_of_pos hy0
    linarith
  obtain ⟨hk1, hkf⟩ := mem_Krange.mp hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hky : (k : ℝ) ≤ ymol θ T := le_trans (Nat.cast_le.mpr hkf) (Nat.floor_le hy0.le)
  have hyT : ymol θ T ≤ T := (Real.log_le_log_iff hy0 hT0).mp hlyL
  have hkT : (k : ℝ) ≤ T := le_trans hky hyT
  have hv0 : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  have hv1 : Real.log k ≤ Real.log (ymol θ T) := Real.log_le_log hk0 hky
  have hx0 : 0 ≤ xk θ T k := by
    unfold xk
    rw [sub_nonneg, div_le_one (by linarith)]
    exact hv1
  have hx1 : xk θ T k ≤ 1 := by
    unfold xk
    have : 0 ≤ Real.log k / Real.log (ymol θ T) := div_nonneg hv0 (by linarith)
    linarith
  have hpi : 0 < 2 * π := by positivity
  have hL0 : 0 ≤ L0 T := by
    unfold L0
    apply Real.log_nonneg
    rw [le_div_iff₀ hpi]
    linarith
  have hL0L : L0 T ≤ Real.log T := by
    rw [L0_eq hT0]
    have : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    linarith
  have hX : 0 < Xk T k := Xk_pos hT0 hk1
  have hkX : (k : ℝ) ≤ Xk T k := by
    unfold Xk
    rw [le_div_iff₀ hpi]
    exact mul_le_mul_of_nonneg_left hTpi hk0.le
  have hkLX : (k : ℝ) * Real.log T ≤ 7 * Xk T k := by
    unfold Xk
    have h2 : 2 * π ≤ 7 := by linarith [Real.pi_lt_d2]
    have h3 : (k : ℝ) * T ≤ 7 * ((k : ℝ) * T / (2 * π)) := by
      rw [← mul_div_assoc, le_div_iff₀ hpi]
      have := mul_pos hk0 hT0
      nlinarith
    have h4 : (k : ℝ) * Real.log T ≤ (k : ℝ) * T := mul_le_mul_of_nonneg_left hLT hk0.le
    linarith
  have hφ : (0 : ℝ) < φ k := by exact_mod_cast Nat.totient_pos.mpr hk1
  have hφk : (φ k : ℝ) ≤ k := by exact_mod_cast Nat.totient_le k
  exact
    { hT0 := hT0
      hT1 := hT1
      hk1 := hk1
      hL1 := hL1
      hly := hly
      hly1 := hly1
      hlyL := hlyL
      hy2 := hy2
      hky := hky
      hkT := hkT
      hv0 := hv0
      hv1 := hv1
      hx0 := hx0
      hx1 := hx1
      hL0 := hL0
      hL0L := hL0L
      hX := hX
      hkX := hkX
      hkLX := hkLX
      hr0 := Real.rpow_nonneg (div_nonneg hk0.le hy0.le) _
      hr1 := Real.rpow_le_one (div_nonneg hk0.le hy0.le) ((div_le_one hy0).mpr hky) (by norm_num)
      hN := one_le_div_totient hk1
      hn0 := div_pos hφ hk0
      hn1 := (div_le_one hk0).mpr hφk
      hnN := by field_simp
      hF := one_le_mobiusF (by norm_num) k
      hs := one_le_s1 hk1 }

structure Wt (θ L ly X kR n N F s1 r ρ : ℝ) : Prop where
  hθ : 0 < θ
  hθ1 : θ ≤ 1
  hL : 1 ≤ L
  hly : ly = θ * L
  hly1 : 1 ≤ ly
  hX : 0 ≤ X
  hk0 : 0 ≤ kR
  hkX : kR ≤ X
  hkLX : kR * L ≤ 7 * X
  hn0 : 0 ≤ n
  hn1 : n ≤ 1
  hnN : n * N = 1
  hN : 1 ≤ N
  hF : 1 ≤ F
  hs : 1 ≤ s1
  hr0 : 0 ≤ r
  hr1 : r ≤ 1
  hρ : ρ = N * F * (s1 + L * r)

theorem Setup.wt {θ T : ℝ} {k : ℕ} (st : Setup θ T k) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    Wt θ (Real.log T) (Real.log (ymol θ T)) (Xk T k) k ((φ k : ℝ) / k) ((k : ℝ) / φ k)
      (mobiusF (1 / 32) k) (s1 k) (((k : ℝ) / ymol θ T) ^ (1 / 32 : ℝ)) (rho θ T k) :=
  { hθ := hθ
    hθ1 := hθ1
    hL := st.hL1
    hly := st.hly
    hly1 := st.hly1
    hX := st.hX.le
    hk0 := Nat.cast_nonneg k
    hkX := st.hkX
    hkLX := st.hkLX
    hn0 := st.hn0.le
    hn1 := st.hn1
    hnN := st.hnN
    hN := st.hN
    hF := st.hF
    hs := st.hs
    hr0 := st.hr0
    hr1 := st.hr1
    hρ := rfl }

namespace Wt

variable {θ L ly X kR n N F s1 r ρ : ℝ}

theorem rho_ge_NFs (W : Wt θ L ly X kR n N F s1 r ρ) : N * F * s1 ≤ ρ := by
  rw [W.hρ]
  have h1 : 0 ≤ N * F := mul_nonneg (by linarith [W.hN]) (by linarith [W.hF])
  have h2 : 0 ≤ L * r := mul_nonneg (by linarith [W.hL]) W.hr0
  exact mul_le_mul_of_nonneg_left (by linarith) h1

theorem rho_ge_F (W : Wt θ L ly X kR n N F s1 r ρ) : F * (1 + L * r) ≤ ρ := by
  rw [W.hρ]
  have hF0 : 0 ≤ F := by linarith [W.hF]
  have h2 : 0 ≤ L * r := mul_nonneg (by linarith [W.hL]) W.hr0
  have h3 : F * (1 + L * r) ≤ F * (s1 + L * r) :=
    mul_le_mul_of_nonneg_left (by linarith [W.hs]) hF0
  have h4 : 0 ≤ F * (s1 + L * r) := mul_nonneg hF0 (by linarith [W.hs])
  have h5 : 1 * (F * (s1 + L * r)) ≤ N * (F * (s1 + L * r)) :=
    mul_le_mul_of_nonneg_right W.hN h4
  calc F * (1 + L * r) ≤ F * (s1 + L * r) := h3
    _ = 1 * (F * (s1 + L * r)) := by ring
    _ ≤ N * (F * (s1 + L * r)) := h5
    _ = N * F * (s1 + L * r) := by ring

theorem rho_ge_NF (W : Wt θ L ly X kR n N F s1 r ρ) : N * F ≤ ρ := by
  have h1 : 0 ≤ N * F := mul_nonneg (by linarith [W.hN]) (by linarith [W.hF])
  have := mul_le_mul_of_nonneg_left W.hs h1
  rw [mul_one] at this
  exact le_trans this W.rho_ge_NFs

theorem one_le_rho (W : Wt θ L ly X kR n N F s1 r ρ) : 1 ≤ ρ :=
  le_trans (one_le_mul_of_one_le_of_one_le W.hN W.hF) W.rho_ge_NF

end Wt

theorem term1_alg {θ L ly X kR n N F s1 r ρ : ℝ} (W : Wt θ L ly X kR n N F s1 r ρ)
    {κ Lam dP S2 LL0 C2 A A' : ℝ} (hC2 : 0 ≤ C2) (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hLam : |Lam| ≤ 2 * L)
    (h2 : |S2 - n * κ * X * Lam ^ 2 / 2| ≤ C2 * X * L * s1)
    (h0 : |LL0 - N * dP / ly| ≤ A * F * (r / ly + 1 / ly ^ 2))
    (hb : |LL0| ≤ A' * N * F / ly) :
    |S2 * LL0 - κ * X * (Lam ^ 2 / 2 * dP / ly)|
      ≤ (C2 * A' / θ + 2 * |κ| * A / θ ^ 2) * X * ρ := by
  have hρ1 := W.rho_ge_NFs
  have hρ2 := W.rho_ge_F
  obtain ⟨hθ, hθ1, hL, hly, hly1, hX, hk0, hkX, hkLX, hn0, hn1, hnN, hN, hF, hs, hr0, hr1, hρ⟩ := W
  have hL0 : 0 < L := by linarith
  have hN0 : 0 < N := by linarith
  have hF0 : 0 < F := by linarith
  have hκ : 0 ≤ |κ| := abs_nonneg κ
  have e : S2 * LL0 - κ * X * (Lam ^ 2 / 2 * dP / ly)
      = (S2 - n * κ * X * Lam ^ 2 / 2) * LL0
        + n * κ * X * Lam ^ 2 / 2 * (LL0 - N * dP / ly) := by
    linear_combination (κ * X * Lam ^ 2 / 2 * dP / ly) * hnN
  rw [e]
  have p1 : |(S2 - n * κ * X * Lam ^ 2 / 2) * LL0| ≤ C2 * A' / θ * X * ρ := by
    calc |(S2 - n * κ * X * Lam ^ 2 / 2) * LL0|
        ≤ (C2 * X * L * s1) * (A' * N * F / ly) := abs_mul_le_mul h2 hb
      _ = C2 * A' / θ * X * (N * F * s1) := by
          rw [hly]
          field_simp
      _ ≤ C2 * A' / θ * X * ρ :=
          mul_le_mul_of_nonneg_left hρ1 (by positivity)
  have q1 : |n * κ * X * Lam ^ 2 / 2| ≤ |κ| * X * (2 * L ^ 2) := by
    have e1 : |n * κ * X * Lam ^ 2 / 2| = n * |κ| * X * |Lam| ^ 2 / 2 := by
      rw [abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg hn0, abs_of_nonneg hX]
      norm_num
    rw [e1]
    have h4 : |Lam| ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hLam 2
    have h5 : n * (|κ| * X * |Lam| ^ 2) ≤ 1 * (|κ| * X * (2 * L) ^ 2) :=
      mul_le_mul hn1 (mul_le_mul_of_nonneg_left h4 (by positivity)) (by positivity) zero_le_one
    nlinarith
  have hθ2 : 1 / θ ≤ 1 / θ ^ 2 := by
    rw [div_le_div_iff₀ hθ (by positivity)]
    nlinarith
  have p2 : |n * κ * X * Lam ^ 2 / 2 * (LL0 - N * dP / ly)| ≤ 2 * |κ| * A / θ ^ 2 * X * ρ := by
    calc |n * κ * X * Lam ^ 2 / 2 * (LL0 - N * dP / ly)|
        ≤ (|κ| * X * (2 * L ^ 2)) * (A * F * (r / ly + 1 / ly ^ 2)) := abs_mul_le_mul q1 h0
      _ = 2 * |κ| * A * X * F * ((L * r) * (1 / θ) + 1 / θ ^ 2) := by
          rw [hly]
          field_simp
      _ ≤ 2 * |κ| * A * X * F * ((L * r) * (1 / θ ^ 2) + 1 / θ ^ 2) := by
          have h6 : (L * r) * (1 / θ) ≤ (L * r) * (1 / θ ^ 2) :=
            mul_le_mul_of_nonneg_left hθ2 (by positivity)
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * |κ| * A / θ ^ 2 * X * (F * (1 + L * r)) := by ring
      _ ≤ 2 * |κ| * A / θ ^ 2 * X * ρ :=
          mul_le_mul_of_nonneg_left hρ2 (by positivity)
  calc |(S2 - n * κ * X * Lam ^ 2 / 2) * LL0 + n * κ * X * Lam ^ 2 / 2 * (LL0 - N * dP / ly)|
      ≤ |(S2 - n * κ * X * Lam ^ 2 / 2) * LL0|
        + |n * κ * X * Lam ^ 2 / 2 * (LL0 - N * dP / ly)| := abs_add_le _ _
    _ ≤ C2 * A' / θ * X * ρ + 2 * |κ| * A / θ ^ 2 * X * ρ := add_le_add p1 p2
    _ = (C2 * A' / θ + 2 * |κ| * A / θ ^ 2) * X * ρ := by ring

theorem term2_alg {θ L ly X kR n N F s1 r ρ : ℝ} (W : Wt θ L ly X kR n N F s1 r ρ)
    {κ Hm Lam v dP P S1 LL0 LL1 C1 A A' : ℝ} (hC1 : 0 ≤ C1) (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hLam : |Lam| ≤ 2 * L) (hv0 : 0 ≤ v) (hv1 : v ≤ ly)
    (hdP : |dP| ≤ 3 / 2) (hP : |P| ≤ 1)
    (h1 : |S1 - n * X * (κ * Lam + Hm)| ≤ C1 * kR)
    (h0 : |LL0 - N * dP / ly| ≤ A * F * (r / ly + 1 / ly ^ 2))
    (h0' : |LL1 + N * P| ≤ A * F * (r + 1 / ly))
    (hb0 : |LL0| ≤ A' * N * F / ly) (hb1 : |LL1| ≤ A' * N * F) :
    |S1 * (v * LL0 + LL1) - κ * X * (Lam * (v * dP / ly - P))|
      ≤ (2 * C1 * A' + 5 / 2 * |Hm| + 4 * A * (|κ| / θ + |Hm|)) * X * ρ := by
  have hρ1 := W.rho_ge_NF
  have hρ2 := W.rho_ge_F
  have hρ3 := W.one_le_rho
  obtain ⟨hθ, hθ1, hL, hly, hly1, hX, hk0, hkX, hkLX, hn0, hn1, hnN, hN, hF, hs, hr0, hr1, hρ⟩ := W
  have hL0 : 0 < L := by linarith
  have hN0 : 0 < N := by linarith
  have hF0 : 0 < F := by linarith
  have hly0 : 0 < ly := by linarith
  have hκ : 0 ≤ |κ| := abs_nonneg κ
  have hHm : 0 ≤ |Hm| := abs_nonneg Hm
  have hvly : v / ly ≤ 1 := (div_le_one hly0).mpr hv1
  have hvly0 : 0 ≤ v / ly := div_nonneg hv0 hly0.le
  have hinv : 1 / ly ≤ 1 := by
    rw [div_le_one hly0]
    exact hly1
  have hinv0 : 0 ≤ 1 / ly := by positivity
  have e : S1 * (v * LL0 + LL1) - κ * X * (Lam * (v * dP / ly - P))
      = (S1 - n * X * (κ * Lam + Hm)) * (v * LL0 + LL1)
        + X * Hm * (v * dP / ly - P)
        + n * X * (κ * Lam + Hm) * (v * (LL0 - N * dP / ly) + (LL1 + N * P)) := by
    linear_combination (X * (κ * Lam + Hm) * (v * dP / ly - P)) * hnN
  rw [e]

  have hB : |v * LL0 + LL1| ≤ 2 * A' * N * F := by
    have h3 : |v * LL0| ≤ A' * N * F := by
      rw [abs_mul, abs_of_nonneg hv0]
      calc v * |LL0| ≤ v * (A' * N * F / ly) := mul_le_mul_of_nonneg_left hb0 hv0
        _ = (v / ly) * (A' * N * F) := by ring
        _ ≤ 1 * (A' * N * F) := mul_le_mul_of_nonneg_right hvly (by positivity)
        _ = A' * N * F := one_mul _
    have := abs_add_le (v * LL0) LL1
    linarith
  have p1 : |(S1 - n * X * (κ * Lam + Hm)) * (v * LL0 + LL1)| ≤ 2 * C1 * A' * X * ρ := by
    calc |(S1 - n * X * (κ * Lam + Hm)) * (v * LL0 + LL1)|
        ≤ (C1 * kR) * (2 * A' * N * F) := abs_mul_le_mul h1 hB
      _ ≤ (C1 * X) * (2 * A' * N * F) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkX hC1) (by positivity)
      _ = 2 * C1 * A' * X * (N * F) := by ring
      _ ≤ 2 * C1 * A' * X * ρ := mul_le_mul_of_nonneg_left hρ1 (by positivity)

  have hm : |v * dP / ly - P| ≤ 5 / 2 := by
    have h3 : |v * dP / ly| ≤ 3 / 2 := by
      have e3 : v * dP / ly = (v / ly) * dP := by ring
      rw [e3, abs_mul, abs_of_nonneg hvly0]
      calc v / ly * |dP| ≤ 1 * (3 / 2) := mul_le_mul hvly hdP (abs_nonneg _) zero_le_one
        _ = 3 / 2 := one_mul _
    have := abs_sub (v * dP / ly) P
    linarith
  have p2 : |X * Hm * (v * dP / ly - P)| ≤ 5 / 2 * |Hm| * X * ρ := by
    have h3 : |X * Hm| ≤ X * |Hm| := by
      rw [abs_mul, abs_of_nonneg hX]
    calc |X * Hm * (v * dP / ly - P)| ≤ (X * |Hm|) * (5 / 2) := abs_mul_le_mul h3 hm
      _ = 5 / 2 * |Hm| * X * 1 := by ring
      _ ≤ 5 / 2 * |Hm| * X * ρ := mul_le_mul_of_nonneg_left hρ3 (by positivity)

  have hεB : |v * (LL0 - N * dP / ly) + (LL1 + N * P)| ≤ 2 * A * F * (r + 1 / ly) := by
    have h3 : |v * (LL0 - N * dP / ly)| ≤ A * F * (r + 1 / ly) := by
      rw [abs_mul, abs_of_nonneg hv0]
      calc v * |LL0 - N * dP / ly| ≤ v * (A * F * (r / ly + 1 / ly ^ 2)) :=
            mul_le_mul_of_nonneg_left h0 hv0
        _ = (v / ly) * (A * F * (r + 1 / ly)) := by
            field_simp
        _ ≤ 1 * (A * F * (r + 1 / ly)) := mul_le_mul_of_nonneg_right hvly (by positivity)
        _ = A * F * (r + 1 / ly) := one_mul _
    have := abs_add_le (v * (LL0 - N * dP / ly)) (LL1 + N * P)
    linarith
  have hS : |n * X * (κ * Lam + Hm)| ≤ X * (2 * |κ| * L + |Hm|) := by
    have h3 : |κ * Lam + Hm| ≤ 2 * |κ| * L + |Hm| := by
      have h4 := abs_add_le (κ * Lam) Hm
      have h5 : |κ * Lam| ≤ |κ| * (2 * L) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hLam hκ
      linarith
    rw [abs_mul, abs_mul, abs_of_nonneg hn0, abs_of_nonneg hX]
    calc n * X * |κ * Lam + Hm| ≤ 1 * X * (2 * |κ| * L + |Hm|) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hn1 hX) h3 (abs_nonneg _) (by positivity)
      _ = X * (2 * |κ| * L + |Hm|) := by ring
  have hθinv : 1 ≤ 1 / θ := by
    rw [le_div_iff₀ hθ]
    linarith
  have hLly : L / ly = 1 / θ := by
    rw [hly]
    field_simp
  have hkey : (2 * |κ| * L + |Hm|) * (r + 1 / ly) ≤ 2 * (|κ| / θ + |Hm|) * (1 + L * r) := by
    have hLr : 0 ≤ L * r := mul_nonneg hL0.le hr0
    have t3 : |κ| * (L * r) ≤ |κ| / θ * (L * r) := by
      have : |κ| * 1 ≤ |κ| * (1 / θ) := mul_le_mul_of_nonneg_left hθinv hκ
      have h9 : |κ| / θ = |κ| * (1 / θ) := by ring
      rw [h9]
      exact mul_le_mul_of_nonneg_right (by linarith) hLr
    have t4 : |Hm| * r ≤ |Hm| * 1 := mul_le_mul_of_nonneg_left hr1 hHm
    have t5 : |Hm| * (1 / ly) ≤ |Hm| * 1 := mul_le_mul_of_nonneg_left hinv hHm
    have t6 : 0 ≤ |Hm| * (L * r) := mul_nonneg hHm hLr
    have e1 : (2 * |κ| * L + |Hm|) * (r + 1 / ly)
        = 2 * (|κ| * (L * r)) + 2 * |κ| * (L / ly) + |Hm| * r + |Hm| * (1 / ly) := by ring
    have e2 : 2 * (|κ| / θ + |Hm|) * (1 + L * r)
        = 2 * (|κ| / θ * (L * r)) + 2 * |κ| * (1 / θ) + 2 * |Hm| + 2 * (|Hm| * (L * r)) := by ring
    rw [e1, e2, hLly]
    linarith
  have p3 : |n * X * (κ * Lam + Hm) * (v * (LL0 - N * dP / ly) + (LL1 + N * P))|
      ≤ 4 * A * (|κ| / θ + |Hm|) * X * ρ := by
    calc |n * X * (κ * Lam + Hm) * (v * (LL0 - N * dP / ly) + (LL1 + N * P))|
        ≤ (X * (2 * |κ| * L + |Hm|)) * (2 * A * F * (r + 1 / ly)) := abs_mul_le_mul hS hεB
      _ = 2 * A * X * F * ((2 * |κ| * L + |Hm|) * (r + 1 / ly)) := by ring
      _ ≤ 2 * A * X * F * (2 * (|κ| / θ + |Hm|) * (1 + L * r)) :=
          mul_le_mul_of_nonneg_left hkey (by positivity)
      _ = 4 * A * (|κ| / θ + |Hm|) * X * (F * (1 + L * r)) := by ring
      _ ≤ 4 * A * (|κ| / θ + |Hm|) * X * ρ := mul_le_mul_of_nonneg_left hρ2 (by positivity)
  calc |(S1 - n * X * (κ * Lam + Hm)) * (v * LL0 + LL1) + X * Hm * (v * dP / ly - P)
        + n * X * (κ * Lam + Hm) * (v * (LL0 - N * dP / ly) + (LL1 + N * P))|
      ≤ |(S1 - n * X * (κ * Lam + Hm)) * (v * LL0 + LL1)| + |X * Hm * (v * dP / ly - P)|
        + |n * X * (κ * Lam + Hm) * (v * (LL0 - N * dP / ly) + (LL1 + N * P))| :=
        abs_add_three _ _ _
    _ ≤ 2 * C1 * A' * X * ρ + 5 / 2 * |Hm| * X * ρ + 4 * A * (|κ| / θ + |Hm|) * X * ρ :=
        add_le_add (add_le_add p1 p2) p3
    _ = (2 * C1 * A' + 5 / 2 * |Hm| + 4 * A * (|κ| / θ + |Hm|)) * X * ρ := by ring

theorem term3_alg {θ L ly X kR n N F s1 r ρ : ℝ} (W : Wt θ L ly X kR n N F s1 r ρ)
    {κ v P S0 LL1 LL2 C0 A A' : ℝ} (hC0 : 0 ≤ C0) (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hv0 : 0 ≤ v) (hv1 : v ≤ ly)
    (h0 : |S0 - n * κ * X| ≤ C0 * kR)
    (h1 : |LL1 + N * P| ≤ A * F * (r + 1 / ly))
    (h2 : |LL2| ≤ A * F)
    (hb1 : |LL1| ≤ A' * N * F) :
    |S0 * (v * LL1 + LL2) + κ * X * (v * P)|
      ≤ (7 * C0 * (A' + A) + 2 * |κ| * A) * X * ρ := by
  have hρ1 := W.rho_ge_NF
  have hρ2 := W.rho_ge_F
  obtain ⟨hθ, hθ1, hL, hly, hly1, hX, hk0, hkX, hkLX, hn0, hn1, hnN, hN, hF, hs, hr0, hr1, hρ⟩ := W
  have hL0 : 0 < L := by linarith
  have hN0 : 0 < N := by linarith
  have hF0 : 0 < F := by linarith
  have hly0 : 0 < ly := by linarith
  have hκ : 0 ≤ |κ| := abs_nonneg κ
  have hlyL : ly ≤ L := by
    rw [hly]
    nlinarith
  have hvly : v / ly ≤ 1 := (div_le_one hly0).mpr hv1
  have e : S0 * (v * LL1 + LL2) + κ * X * (v * P)
      = (S0 - n * κ * X) * (v * LL1 + LL2)
        + n * κ * X * (v * (LL1 + N * P) + LL2) := by
    linear_combination (-(κ * X * (v * P))) * hnN
  rw [e]

  have hD : |v * LL1 + LL2| ≤ (A' + A) * (N * F) * ly := by
    have h3 : |v * LL1| ≤ ly * (A' * N * F) := by
      rw [abs_mul, abs_of_nonneg hv0]
      exact mul_le_mul hv1 hb1 (abs_nonneg _) hly0.le
    have h4 : A * F ≤ ly * (A * (N * F)) := by
      have h5 : A * F * 1 ≤ A * F * N := mul_le_mul_of_nonneg_left hN (by positivity)
      have h6 : 1 * (A * (N * F)) ≤ ly * (A * (N * F)) :=
        mul_le_mul_of_nonneg_right hly1 (by positivity)
      linarith
    have := abs_add_le (v * LL1) LL2
    calc |v * LL1 + LL2| ≤ ly * (A' * N * F) + ly * (A * (N * F)) := by linarith
      _ = (A' + A) * (N * F) * ly := by ring
  have p1 : |(S0 - n * κ * X) * (v * LL1 + LL2)| ≤ 7 * C0 * (A' + A) * X * ρ := by
    have h3 : kR * ly ≤ 7 * X := le_trans (mul_le_mul_of_nonneg_left hlyL hk0) hkLX
    calc |(S0 - n * κ * X) * (v * LL1 + LL2)|
        ≤ (C0 * kR) * ((A' + A) * (N * F) * ly) := abs_mul_le_mul h0 hD
      _ = C0 * (A' + A) * (N * F) * (kR * ly) := by ring
      _ ≤ C0 * (A' + A) * (N * F) * (7 * X) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 7 * C0 * (A' + A) * X * (N * F) := by ring
      _ ≤ 7 * C0 * (A' + A) * X * ρ := mul_le_mul_of_nonneg_left hρ1 (by positivity)
  have hεD : |v * (LL1 + N * P) + LL2| ≤ 2 * A * (F * (1 + L * r)) := by
    have h3 : |v * (LL1 + N * P)| ≤ A * F * (L * r + 1) := by
      rw [abs_mul, abs_of_nonneg hv0]
      have h4 : v * (r + 1 / ly) ≤ L * r + 1 := by
        have h5 : v * r ≤ L * r := mul_le_mul_of_nonneg_right (le_trans hv1 hlyL) hr0
        have h6 : v * (1 / ly) = v / ly := by ring
        have h7 : v * (r + 1 / ly) = v * r + v * (1 / ly) := by ring
        rw [h7, h6]
        linarith
      calc v * |LL1 + N * P| ≤ v * (A * F * (r + 1 / ly)) :=
            mul_le_mul_of_nonneg_left h1 hv0
        _ = A * F * (v * (r + 1 / ly)) := by ring
        _ ≤ A * F * (L * r + 1) := mul_le_mul_of_nonneg_left h4 (by positivity)
    have h8 : A * F ≤ A * F * (L * r + 1) := by
      have h9 : 0 ≤ L * r := mul_nonneg hL0.le hr0
      have h10 : A * F * 1 ≤ A * F * (L * r + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have := abs_add_le (v * (LL1 + N * P)) LL2
    calc |v * (LL1 + N * P) + LL2| ≤ A * F * (L * r + 1) + A * F * (L * r + 1) := by linarith
      _ = 2 * A * (F * (1 + L * r)) := by ring
  have p2 : |n * κ * X * (v * (LL1 + N * P) + LL2)| ≤ 2 * |κ| * A * X * ρ := by
    have h3 : |n * κ * X| ≤ |κ| * X := by
      rw [abs_mul, abs_mul, abs_of_nonneg hn0, abs_of_nonneg hX]
      have h4 : n * (|κ| * X) ≤ 1 * (|κ| * X) := mul_le_mul_of_nonneg_right hn1 (by positivity)
      linarith
    calc |n * κ * X * (v * (LL1 + N * P) + LL2)|
        ≤ (|κ| * X) * (2 * A * (F * (1 + L * r))) := abs_mul_le_mul h3 hεD
      _ = 2 * |κ| * A * X * (F * (1 + L * r)) := by ring
      _ ≤ 2 * |κ| * A * X * ρ := mul_le_mul_of_nonneg_left hρ2 (by positivity)
  calc |(S0 - n * κ * X) * (v * LL1 + LL2) + n * κ * X * (v * (LL1 + N * P) + LL2)|
      ≤ |(S0 - n * κ * X) * (v * LL1 + LL2)| + |n * κ * X * (v * (LL1 + N * P) + LL2)| :=
        abs_add_le _ _
    _ ≤ 7 * C0 * (A' + A) * X * ρ + 2 * |κ| * A * X * ρ := add_le_add p1 p2
    _ = (7 * C0 * (A' + A) + 2 * |κ| * A) * X * ρ := by ring

theorem term4a_alg {θ L ly X kR n N F s1 r ρ : ℝ} (W : Wt θ L ly X kR n N F s1 r ρ)
    {κ pR q lg2 vpv dPp S LL0p rp Cs A A' : ℝ} (hCs : 0 ≤ Cs) (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hp : 0 < pR) (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (hlg : 0 ≤ lg2) (hrp : 0 ≤ rp)
    (hvp : vpv = lg2 * q ^ 2 / pR)
    (hS : |S - n * κ * X * q| ≤ Cs * kR)
    (h0 : |LL0p - N * q * dPp / ly| ≤ A * (3 * F) * (rp / ly + 1 / ly ^ 2))
    (hb : |LL0p| ≤ A' * (N * q) * (3 * F) / ly) :
    |lg2 * S * (-(1 / pR) * LL0p) + κ * X / ly * (vpv * dPp)|
      ≤ lg2 / pR * (6 * Cs * A' * N * F * kR / ly)
        + (lg2 / pR * rp) * (6 * |κ| * A * X * F / ly)
        + lg2 / pR * (6 * |κ| * A * X * F / ly ^ 2) := by
  obtain ⟨hθ, hθ1, hL, hly, hly1, hX, hk0, hkX, hkLX, hn0, hn1, hnN, hN, hF, hs, hr0, hr1, hρ⟩ := W
  have hN0 : 0 < N := by linarith
  have hF0 : 0 < F := by linarith
  have hly0 : 0 < ly := by linarith
  have hq0 : 0 < q := by linarith
  have hκ : 0 ≤ |κ| := abs_nonneg κ
  have hlp : 0 ≤ lg2 / pR := div_nonneg hlg hp.le
  have e : lg2 * S * (-(1 / pR) * LL0p) + κ * X / ly * (vpv * dPp)
      = -(lg2 / pR) * ((S - n * κ * X * q) * LL0p
          + n * κ * X * q * (LL0p - N * q * dPp / ly)) := by
    rw [hvp]
    linear_combination (-(lg2 / pR * κ * X * q ^ 2 * dPp / ly)) * hnN
  rw [e, abs_mul, abs_neg, abs_of_nonneg hlp]
  have hb' : |LL0p| ≤ 6 * A' * N * F / ly := by
    refine le_trans hb ?_
    have h3 : A' * (N * q) * (3 * F) / ly = q * (3 * A' * N * F / ly) := by ring
    have h4 : 6 * A' * N * F / ly = 2 * (3 * A' * N * F / ly) := by ring
    rw [h3, h4]
    exact mul_le_mul_of_nonneg_right hq2 (by positivity)
  have p1 : |(S - n * κ * X * q) * LL0p| ≤ 6 * Cs * A' * N * F * kR / ly := by
    calc |(S - n * κ * X * q) * LL0p| ≤ (Cs * kR) * (6 * A' * N * F / ly) :=
          abs_mul_le_mul hS hb'
      _ = 6 * Cs * A' * N * F * kR / ly := by ring
  have h5 : |n * κ * X * q| ≤ 2 * |κ| * X := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hn0, abs_of_nonneg hX, abs_of_nonneg hq0.le]
    calc n * |κ| * X * q = n * (|κ| * X * q) := by ring
      _ ≤ 1 * (|κ| * X * 2) :=
          mul_le_mul hn1 (mul_le_mul_of_nonneg_left hq2 (by positivity)) (by positivity)
            zero_le_one
      _ = 2 * |κ| * X := by ring
  have p2 : |n * κ * X * q * (LL0p - N * q * dPp / ly)|
      ≤ rp * (6 * |κ| * A * X * F / ly) + 6 * |κ| * A * X * F / ly ^ 2 := by
    calc |n * κ * X * q * (LL0p - N * q * dPp / ly)|
        ≤ (2 * |κ| * X) * (A * (3 * F) * (rp / ly + 1 / ly ^ 2)) := abs_mul_le_mul h5 h0
      _ = rp * (6 * |κ| * A * X * F / ly) + 6 * |κ| * A * X * F / ly ^ 2 := by ring
  have h6 := abs_add_le ((S - n * κ * X * q) * LL0p)
    (n * κ * X * q * (LL0p - N * q * dPp / ly))
  calc lg2 / pR * |(S - n * κ * X * q) * LL0p + n * κ * X * q * (LL0p - N * q * dPp / ly)|
      ≤ lg2 / pR * (6 * Cs * A' * N * F * kR / ly
          + (rp * (6 * |κ| * A * X * F / ly) + 6 * |κ| * A * X * F / ly ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) hlp
    _ = lg2 / pR * (6 * Cs * A' * N * F * kR / ly)
        + (lg2 / pR * rp) * (6 * |κ| * A * X * F / ly)
        + lg2 / pR * (6 * |κ| * A * X * F / ly ^ 2) := by ring

theorem term4a_sum_alg {θ L ly X kR n N F s1 r ρ : ℝ} (W : Wt θ L ly X kR n N F s1 r ρ)
    {κ Cs A A' As Sa Sb lz : ℝ} (hCs : 0 ≤ Cs) (hA : 0 ≤ A) (hA' : 0 ≤ A') (hAs : 0 ≤ As)
    (hlz0 : 0 ≤ lz) (hlz : lz ≤ ly)
    (hSa : Sa ≤ As * (1 + lz) ^ 2) (hSb : Sb ≤ As * (1 + lz)) :
    Sa * (6 * Cs * A' * N * F * kR / ly) + Sb * (6 * |κ| * A * X * F / ly)
        + Sa * (6 * |κ| * A * X * F / ly ^ 2)
      ≤ (168 * Cs * A' * As + 36 * |κ| * A * As) * X * ρ := by
  have hρ1 := W.rho_ge_NF
  have hρ3 := W.one_le_rho
  obtain ⟨hθ, hθ1, hL, hly, hly1, hX, hk0, hkX, hkLX, hn0, hn1, hnN, hN, hF, hs, hr0, hr1, hρ⟩ := W
  have hL0 : 0 < L := by linarith
  have hN0 : 0 < N := by linarith
  have hF0 : 0 < F := by linarith
  have hly0 : 0 < ly := by linarith
  have hκ : 0 ≤ |κ| := abs_nonneg κ
  have hlyL : ly ≤ L := by
    rw [hly]
    nlinarith
  have hFρ : F ≤ ρ := by
    have : 1 * F ≤ N * F := mul_le_mul_of_nonneg_right hN hF0.le
    linarith
  have h1 : 1 + lz ≤ 2 * ly := by linarith
  have hSa' : Sa ≤ As * (4 * ly ^ 2) := by
    refine le_trans hSa (mul_le_mul_of_nonneg_left ?_ hAs)
    have : (1 + lz) ^ 2 ≤ (2 * ly) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    linarith [this, (by ring : (2 * ly) ^ 2 = 4 * ly ^ 2)]
  have hSb' : Sb ≤ As * (2 * ly) := le_trans hSb (mul_le_mul_of_nonneg_left h1 hAs)
  have hkly : kR * ly ≤ 7 * X := le_trans (mul_le_mul_of_nonneg_left hlyL hk0) hkLX
  have t1 : Sa * (6 * Cs * A' * N * F * kR / ly) ≤ 168 * Cs * A' * As * X * ρ := by
    calc Sa * (6 * Cs * A' * N * F * kR / ly)
        ≤ As * (4 * ly ^ 2) * (6 * Cs * A' * N * F * kR / ly) :=
          mul_le_mul_of_nonneg_right hSa' (by positivity)
      _ = 24 * Cs * A' * As * (N * F) * (kR * ly) := by
          field_simp
          ring
      _ ≤ 24 * Cs * A' * As * (N * F) * (7 * X) :=
          mul_le_mul_of_nonneg_left hkly (by positivity)
      _ = 168 * Cs * A' * As * X * (N * F) := by ring
      _ ≤ 168 * Cs * A' * As * X * ρ := mul_le_mul_of_nonneg_left hρ1 (by positivity)
  have t2 : Sb * (6 * |κ| * A * X * F / ly) ≤ 12 * |κ| * A * As * X * ρ := by
    calc Sb * (6 * |κ| * A * X * F / ly)
        ≤ As * (2 * ly) * (6 * |κ| * A * X * F / ly) :=
          mul_le_mul_of_nonneg_right hSb' (by positivity)
      _ = 12 * |κ| * A * As * X * F := by
          field_simp
          ring
      _ ≤ 12 * |κ| * A * As * X * ρ := mul_le_mul_of_nonneg_left hFρ (by positivity)
  have t3 : Sa * (6 * |κ| * A * X * F / ly ^ 2) ≤ 24 * |κ| * A * As * X * ρ := by
    calc Sa * (6 * |κ| * A * X * F / ly ^ 2)
        ≤ As * (4 * ly ^ 2) * (6 * |κ| * A * X * F / ly ^ 2) :=
          mul_le_mul_of_nonneg_right hSa' (by positivity)
      _ = 24 * |κ| * A * As * X * F := by
          field_simp
          ring
      _ ≤ 24 * |κ| * A * As * X * ρ := mul_le_mul_of_nonneg_left hFρ (by positivity)
  calc Sa * (6 * Cs * A' * N * F * kR / ly) + Sb * (6 * |κ| * A * X * F / ly)
        + Sa * (6 * |κ| * A * X * F / ly ^ 2)
      ≤ 168 * Cs * A' * As * X * ρ + 12 * |κ| * A * As * X * ρ + 24 * |κ| * A * As * X * ρ :=
        add_le_add (add_le_add t1 t2) t3
    _ = (168 * Cs * A' * As + 36 * |κ| * A * As) * X * ρ := by ring

end BHB.MT.PK
end
end Src_BHB_MainT1_PerKAux1
