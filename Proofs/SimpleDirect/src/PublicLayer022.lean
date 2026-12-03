/- Public analytic layer from Kristian Muri Knausgård's Lean development "A formal proof, assuming the
   Riemann hypothesis, that at least 85.669% of the zeros of the Riemann zeta function are distinct"
   (28 November 2026, Apache-2.0), split by source section into modules for separate compilation.
   NOTICE.md reproduces the original notice and credits and records the one modified line.
   Redistributed by Michael Devine, mike@circumjovial.com, https://circumjovial.com
   SPDX-License-Identifier: Apache-2.0 -/
import PublicLayer021
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section Src_BHB_MainTP_MellinHAux1

open MeasureTheory Complex Filter Topology
open scoped BigOperators Real SchwartzMap

noncomputable section

namespace BHB.MTP.HT

open BHB.MT

structure Tower (D : ℕ → ℝ → ℝ) : Prop where
  hasDeriv : ∀ (j : ℕ) (x : ℝ), HasDerivAt (D j) (D (j + 1) x) x
  decay : ∀ j n : ℕ, ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → |D j x| ≤ C / (1 + x) ^ n

variable {D : ℕ → ℝ → ℝ}

theorem Tower.continuous (hD : Tower D) (j : ℕ) : Continuous (D j) :=
  continuous_iff_continuousAt.mpr fun x => (hD.hasDeriv j x).continuousAt

theorem Tower.decay' (hD : Tower D) (j n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → |D j x| ≤ C / (1 + x) ^ n := by
  obtain ⟨C, hC⟩ := hD.decay j n
  refine ⟨|C|, abs_nonneg _, fun x hx => (hC x hx).trans ?_⟩
  exact div_le_div_of_nonneg_right (le_abs_self C) (by positivity)

theorem Tower.iteratedDeriv_eq (hD : Tower D) (j : ℕ) : iteratedDeriv j (D 0) = D j := by
  induction j with
  | zero => exact iteratedDeriv_zero
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun x => (hD.hasDeriv j x).deriv

theorem Tower.continuous_ofReal (hD : Tower D) (j : ℕ) :
    Continuous (fun x : ℝ => ((D j x : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.comp (hD.continuous j)

theorem Tower.locallyIntegrableOn (hD : Tower D) (j : ℕ) :
    LocallyIntegrableOn (fun x : ℝ => ((D j x : ℝ) : ℂ)) (Set.Ioi 0) :=
  (hD.continuous_ofReal j).locallyIntegrable.locallyIntegrableOn _

theorem Tower.isBigO_atTop (hD : Tower D) (j n : ℕ) :
    (fun x : ℝ => ((D j x : ℝ) : ℂ)) =O[atTop] (fun x : ℝ => x ^ (-(n : ℝ))) := by
  obtain ⟨C, hC0, hC⟩ := hD.decay' j n
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Complex.norm_real, Real.norm_eq_abs, Real.rpow_neg hx.le, Real.rpow_natCast,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hx n)), ← div_eq_mul_inv]
  refine (hC x hx.le).trans ?_
  exact div_le_div_of_nonneg_left hC0 (pow_pos hx n) (pow_le_pow_left₀ hx.le (by linarith) n)

theorem Tower.isBigO_zero (hD : Tower D) (j : ℕ) :
    (fun x : ℝ => ((D j x : ℝ) : ℂ)) =O[𝓝[>] 0] (fun x : ℝ => x ^ (-(0 : ℝ))) := by
  obtain ⟨C, hC0, hC⟩ := hD.decay' j 0
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  have hx0 : (0 : ℝ) < x := hx
  rw [Complex.norm_real, Real.norm_eq_abs, neg_zero, Real.rpow_zero, norm_one, mul_one]
  have h := hC x hx0.le
  rwa [pow_zero, div_one] at h

theorem mellinConvergent_tower (hD : Tower D) (j : ℕ) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun x : ℝ => ((D j x : ℝ) : ℂ)) s := by
  obtain ⟨n, hn⟩ := exists_nat_gt s.re
  exact mellinConvergent_of_isBigO_rpow (hD.locallyIntegrableOn j) (hD.isBigO_atTop j n) hn
    (hD.isBigO_zero j) hs

theorem mellin_tower_differentiableAt (hD : Tower D) (j : ℕ) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (mellin (fun x : ℝ => ((D j x : ℝ) : ℂ))) s := by
  obtain ⟨n, hn⟩ := exists_nat_gt s.re
  exact mellin_differentiableAt_of_isBigO_rpow (hD.locallyIntegrableOn j) (hD.isBigO_atTop j n) hn
    (hD.isBigO_zero j) hs

theorem mellin_tower_succ (hD : Tower D) (j : ℕ) {s : ℂ} (hs : 0 < s.re) :
    mellin (fun x : ℝ => ((D j x : ℝ) : ℂ)) s
      = -(1 / s) * mellin (fun x : ℝ => ((D (j + 1) x : ℝ) : ℂ)) (s + 1) := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    simp at hs
  have hns : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  set u : ℝ → ℂ := fun x => ((D j x : ℝ) : ℂ) with hu
  set u' : ℝ → ℂ := fun x => ((D (j + 1) x : ℝ) : ℂ) with hu'
  set v : ℝ → ℂ := fun x => (x : ℂ) ^ s / s with hv
  set v' : ℝ → ℂ := fun x => (x : ℂ) ^ (s - 1) with hv'
  have hud : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt u (u' x) x :=
    fun x _ => (hD.hasDeriv j x).ofReal_comp
  have hvd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt v (v' x) x := by
    intro x hx
    have h := (hasDerivAt_ofReal_cpow_const (ne_of_gt hx) hs0).div_const s
    rw [mul_div_cancel_left₀ _ hs0] at h
    exact h
  have h1 : IntegrableOn (u * v') (Set.Ioi 0) := by
    have h := mellinConvergent_tower hD j hs
    unfold MellinConvergent at h
    refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply, hu, hv', smul_eq_mul]
    ring
  have h2 : IntegrableOn (u' * v) (Set.Ioi 0) := by
    have h := (mellinConvergent_tower hD (j + 1) (s := s + 1)
      (by rw [Complex.add_re, Complex.one_re]; linarith)).div_const s
    unfold MellinConvergent at h
    refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply, hu', hv, smul_eq_mul, add_sub_cancel_right]
    ring

  obtain ⟨C0, hC00, hC0⟩ := hD.decay' j 0
  obtain ⟨n, hn⟩ := exists_nat_gt s.re
  obtain ⟨Cn, hCn0, hCn⟩ := hD.decay' j n
  have hnorm : ∀ x : ℝ, 0 < x → ‖(u * v) x‖ = |D j x| * x ^ s.re / ‖s‖ := by
    intro x hx
    simp only [Pi.mul_apply, hu, hv, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hx]
    ring
  have h3 : Tendsto (u * v) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => C0 * x ^ s.re / ‖s‖) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 s.re (Or.inr hs.le)).tendsto
      rw [Real.zero_rpow hs.ne'] at h
      have h' := ((h.const_mul C0).div_const ‖s‖).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using h'
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    have hx0 : (0 : ℝ) < x := hx
    rw [hnorm x hx0]
    have h := hC0 x hx0.le
    rw [pow_zero, div_one] at h
    have hp : 0 ≤ x ^ s.re := Real.rpow_nonneg hx0.le _
    gcongr
  have h4 : Tendsto (u * v) atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => Cn * x ^ (-((n : ℝ) - s.re)) / ‖s‖) atTop (𝓝 0) := by
      have h := tendsto_rpow_neg_atTop (show 0 < (n : ℝ) - s.re by linarith)
      simpa using (h.const_mul Cn).div_const ‖s‖
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [hnorm x hx]
    have hp : 0 < x ^ s.re := Real.rpow_pos_of_pos hx _
    have e : x ^ (-((n : ℝ) - s.re)) = x ^ s.re / x ^ n := by
      rw [neg_sub, Real.rpow_sub hx, Real.rpow_natCast]
    rw [e]
    have h := (hCn x hx.le).trans
      (div_le_div_of_nonneg_left hCn0 (pow_pos hx n) (pow_le_pow_left₀ hx.le (by linarith) n))
    calc |D j x| * x ^ s.re / ‖s‖ ≤ Cn / x ^ n * x ^ s.re / ‖s‖ := by gcongr
      _ = Cn * (x ^ s.re / x ^ n) / ‖s‖ := by ring
  have key := integral_Ioi_mul_deriv_eq_deriv_mul hud hvd h1 h2 h3 h4
  have e1 : mellin (fun x : ℝ => ((D j x : ℝ) : ℂ)) s = ∫ x in Set.Ioi (0 : ℝ), u x * v' x := by
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    simp only [hu, hv', smul_eq_mul]
    ring
  have e2 : (∫ x in Set.Ioi (0 : ℝ), u' x * v x)
      = (1 / s) * mellin (fun x : ℝ => ((D (j + 1) x : ℝ) : ℂ)) (s + 1) := by
    unfold mellin
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    simp only [hu', hv, smul_eq_mul, add_sub_cancel_right]
    ring
  rw [e1, key, e2]
  ring

theorem mellin_tower_iter (hD : Tower D) (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    mellin (fun x : ℝ => ((D 0 x : ℝ) : ℂ)) s
      = (-1) ^ k / (∏ j ∈ Finset.range k, (s + (j : ℂ)))
          * mellin (fun x : ℝ => ((D k x : ℝ) : ℂ)) (s + (k : ℂ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : 0 < (s + (k : ℂ)).re := by
      rw [Complex.add_re, Complex.natCast_re]
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have e : s + (k : ℂ) + 1 = s + ((k + 1 : ℕ) : ℂ) := by
      push_cast
      ring
    rw [ih, mellin_tower_succ hD k hk, Finset.prod_range_succ, e, pow_succ]
    generalize s + (k : ℂ) = z
    generalize ∏ j ∈ Finset.range k, (s + (j : ℂ)) = P
    ring

theorem norm_mellin_tower_le (hD : Tower D) (j : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖mellin (fun x : ℝ => ((D j x : ℝ) : ℂ)) s‖ ≤ B := by
  set g : ℝ → ℝ := fun x => (x ^ (a - 1) + x ^ (b - 1)) * |D j x| with hg
  have hmeas : AEStronglyMeasurable (fun x : ℝ => ((D j x : ℝ) : ℂ))
      (volume.restrict (Set.Ioi 0)) := (hD.continuous_ofReal j).aestronglyMeasurable
  have hgi : IntegrableOn g (Set.Ioi 0) := by
    have h1 := (mellin_convergent_iff_norm (f := fun x : ℝ => ((D j x : ℝ) : ℂ))
      (Set.Subset.refl _) measurableSet_Ioi hmeas).mp
      (mellinConvergent_tower hD j (s := (a : ℂ)) (by simpa using ha))
    have h2 := (mellin_convergent_iff_norm (f := fun x : ℝ => ((D j x : ℝ) : ℂ))
      (Set.Subset.refl _) measurableSet_Ioi hmeas).mp
      (mellinConvergent_tower hD j (s := (b : ℂ)) (by simpa using lt_of_lt_of_le ha hab))
    refine (h1.add h2).congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply, hg, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs]
    ring
  refine ⟨∫ x in Set.Ioi (0 : ℝ), g x,
    setIntegral_nonneg measurableSet_Ioi (fun x hx => ?_), fun s h1 h2 => ?_⟩
  · have hx0 : (0 : ℝ) < x := hx
    have := Real.rpow_nonneg hx0.le (a - 1)
    have := Real.rpow_nonneg hx0.le (b - 1)
    simp only [hg]
    positivity
  · unfold mellin
    refine norm_integral_le_of_norm_le hgi ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : (0 : ℝ) < x := hx
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real, Real.norm_eq_abs,
      Complex.sub_re, Complex.one_re]
    simp only [hg]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have ha' := Real.rpow_nonneg hx0.le (a - 1)
    have hb' := Real.rpow_nonneg hx0.le (b - 1)
    rcases le_total x 1 with hx1 | hx1
    · have := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (show a - 1 ≤ s.re - 1 by linarith)
      linarith
    · have := Real.rpow_le_rpow_of_exponent_le hx1 (show s.re - 1 ≤ b - 1 by linarith)
      linarith

theorem abs_im_pow_le_norm_prod (s : ℂ) (k : ℕ) :
    |s.im| ^ k ≤ ‖∏ j ∈ Finset.range k, (s + (j : ℂ))‖ := by
  rw [norm_prod]
  calc |s.im| ^ k = ∏ _j ∈ Finset.range k, |s.im| := by simp
    _ ≤ ∏ j ∈ Finset.range k, ‖s + (j : ℂ)‖ :=
        Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => by
          have h := Complex.abs_im_le_norm (s + (j : ℂ))
          simpa using h)

theorem mellin_tower_decay (hD : Tower D) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖mellin (fun x : ℝ => ((D 0 x : ℝ) : ℂ)) s‖ ≤ C * (1 + |s.im|) ^ (-(k : ℝ)) := by
  obtain ⟨B0, hB0, hB0'⟩ := norm_mellin_tower_le hD 0 ha hab
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨Bk, hBk, hBk'⟩ := norm_mellin_tower_le hD k (a := a + k) (b := b + k)
    (by linarith) (by linarith)
  refine ⟨2 ^ k * (B0 + Bk), by positivity, fun s h1 h2 => ?_⟩
  have hpos : 0 < 1 + |s.im| := by positivity
  rw [Real.rpow_neg hpos.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos k)]
  rcases le_total |s.im| 1 with ht | ht
  · have hM := hB0' s h1 h2
    have hp : (1 + |s.im|) ^ k ≤ 2 ^ k := pow_le_pow_left₀ hpos.le (by linarith) k
    calc ‖mellin (fun x : ℝ => ((D 0 x : ℝ) : ℂ)) s‖ * (1 + |s.im|) ^ k
        ≤ B0 * 2 ^ k := mul_le_mul hM hp (by positivity) hB0
      _ ≤ 2 ^ k * (B0 + Bk) := by nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) k]
  · have hs : 0 < s.re := by linarith
    rw [mellin_tower_iter hD k hs, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow]
    have hP := abs_im_pow_le_norm_prod s k
    have hPpos : 0 < ‖∏ j ∈ Finset.range k, (s + (j : ℂ))‖ :=
      lt_of_lt_of_le (pow_pos (by linarith) k) hP
    have hM := hBk' (s + (k : ℂ))
      (by rw [Complex.add_re, Complex.natCast_re]; linarith)
      (by rw [Complex.add_re, Complex.natCast_re]; linarith)
    have h3 : (1 + |s.im|) ^ k ≤ 2 ^ k * ‖∏ j ∈ Finset.range k, (s + (j : ℂ))‖ := by
      calc (1 + |s.im|) ^ k ≤ (2 * |s.im|) ^ k := pow_le_pow_left₀ hpos.le (by linarith) k
        _ = 2 ^ k * |s.im| ^ k := mul_pow _ _ _
        _ ≤ 2 ^ k * ‖∏ j ∈ Finset.range k, (s + (j : ℂ))‖ := by gcongr
    calc 1 / ‖∏ j ∈ Finset.range k, (s + (j : ℂ))‖
          * ‖mellin (fun x : ℝ => ((D k x : ℝ) : ℂ)) (s + (k : ℂ))‖ * (1 + |s.im|) ^ k
        ≤ 1 / ‖∏ j ∈ Finset.range k, (s + (j : ℂ))‖ * Bk
            * (2 ^ k * ‖∏ j ∈ Finset.range k, (s + (j : ℂ))‖) := by gcongr
      _ = 2 ^ k * Bk := by field_simp
      _ ≤ 2 ^ k * (B0 + Bk) := by nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) k]

def schD (F : 𝓢(ℝ, ℂ)) : ℕ → 𝓢(ℝ, ℂ)
  | 0 => F
  | j + 1 => SchwartzMap.derivCLM ℝ ℂ (schD F j)

def symD (F : 𝓢(ℝ, ℂ)) (j : ℕ) (x : ℝ) : ℝ :=
  (schD F j x).re + (-1) ^ j * (schD F j (-x)).re

theorem tower_symD (F : 𝓢(ℝ, ℂ)) : Tower (symD F) where
  hasDeriv := fun j x => by
    have h1 : HasDerivAt (fun x : ℝ => (schD F j x).re) ((schD F (j + 1) x).re) x :=
      WT.schwartz_re_hasDerivAt (schD F j) x
    have h2 : HasDerivAt (fun x : ℝ => (schD F j (-x)).re) ((schD F (j + 1) (-x)).re * (-1)) x :=
      (WT.schwartz_re_hasDerivAt (schD F j) (-x)).comp x (hasDerivAt_neg x)
    have h3 := h1.add (h2.const_mul ((-1 : ℝ) ^ j))
    have e : symD F (j + 1) x
        = (schD F (j + 1) x).re + (-1 : ℝ) ^ j * ((schD F (j + 1) (-x)).re * (-1)) := by
      unfold symD
      rw [pow_succ]
      ring
    rw [e]
    exact h3
  decay := fun j n => by
    obtain ⟨C, hC0, hC⟩ := WT.schwartz_decay (schD F j) n
    refine ⟨2 * C, fun x hx => ?_⟩
    have a1 := (Complex.abs_re_le_norm _).trans (hC x)
    have a2 := (Complex.abs_re_le_norm _).trans (hC (-x))
    rw [abs_neg] at a2
    rw [abs_of_nonneg hx] at a1 a2
    unfold symD
    have t : |(schD F j x).re + (-1) ^ j * (schD F j (-x)).re|
        ≤ |(schD F j x).re| + |(schD F j (-x)).re| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have e : 2 * C / (1 + x) ^ n = C / (1 + x) ^ n + C / (1 + x) ^ n := by ring
    rw [e]
    linarith

theorem symD_zero (F : 𝓢(ℝ, ℂ)) : symD F 0 = Hsym (fun x : ℝ => (F x).re) := by
  funext x
  simp [symD, schD, Hsym]

end BHB.MTP.HT
end
end Src_BHB_MainTP_MellinHAux1

section Src_BHB_MainTP_MellinH

open MeasureTheory Complex
open scoped BigOperators Real

noncomputable section

namespace BHB.MTP

open BHB.MT

namespace HT

theorem exists_tower (w : Weight) : ∃ D : ℕ → ℝ → ℝ, Tower D ∧ D 0 = Hsym w.h := by
  obtain ⟨F, hF⟩ := WT.weight_eq_re w
  refine ⟨symD F, tower_symD F, ?_⟩
  rw [symD_zero, hF]

end HT

theorem contDiff_Hsym (w : Weight) (n : ℕ) : ContDiff ℝ n (Hsym w.h) := by
  have hc : ContDiff ℝ n w.h := weight_contDiff w n
  have hc' : ContDiff ℝ n (fun x : ℝ => w.h x + w.h (-x)) := hc.add (hc.comp contDiff_neg)
  exact hc'

theorem mellinConvergent_Hsym (w : Weight) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun x : ℝ => ((Hsym w.h x : ℝ) : ℂ)) s := by
  obtain ⟨D, hD, h0⟩ := HT.exists_tower w
  rw [← h0]
  exact HT.mellinConvergent_tower hD 0 hs

theorem Ht_differentiableAt (w : Weight) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (Ht w.h) s := by
  obtain ⟨D, hD, h0⟩ := HT.exists_tower w
  have h := HT.mellin_tower_differentiableAt hD 0 hs
  rw [h0] at h
  exact h

namespace HT

theorem Ht_decay_strip (w : Weight) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖Ht w.h s‖ ≤ C * (1 + |s.im|) ^ (-(k : ℝ)) := by
  obtain ⟨D, hD, h0⟩ := exists_tower w
  have h := mellin_tower_decay hD ha hab k
  rw [h0] at h
  exact h

theorem continuous_Ht_line (w : Weight) {c : ℝ} (hc : 0 < c) :
    Continuous (fun t : ℝ => Ht w.h ((c : ℂ) + t * I)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have h1 : ContinuousAt (Ht w.h) ((c : ℂ) + t * I) :=
    (Ht_differentiableAt w (by simpa using hc)).continuousAt
  have h2 : ContinuousAt (fun t : ℝ => (c : ℂ) + t * I) t := by fun_prop
  exact ContinuousAt.comp (g := Ht w.h) h1 h2

theorem integrable_Ht_line (w : Weight) {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => Ht w.h ((c : ℂ) + t * I)) := by
  obtain ⟨C, hC0, hC⟩ := Ht_decay_strip w hc le_rfl 2
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul C)
    (continuous_Ht_line w hc).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  have h := hC ((c : ℂ) + t * I) (by simp) (by simp)
  have him : ((c : ℂ) + t * I).im = t := by simp
  rw [him] at h
  refine h.trans ?_
  have hpos : (0 : ℝ) < 1 + |t| := by positivity
  rw [Real.rpow_neg hpos.le, Real.rpow_natCast]
  refine mul_le_mul_of_nonneg_left ?_ hC0
  refine inv_anti₀ (by positivity) ?_
  nlinarith [abs_nonneg t, sq_abs t]

theorem mellin_inversion_Hsym (w : Weight) {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 < x) :
    (∫ t : ℝ, ((x : ℝ) : ℂ) ^ (-((c : ℂ) + t * I)) • Ht w.h ((c : ℂ) + t * I))
      = (2 * π : ℂ) * ((Hsym w.h x : ℝ) : ℂ) := by
  have hconv : MellinConvergent (fun x : ℝ => ((Hsym w.h x : ℝ) : ℂ)) (c : ℂ) :=
    mellinConvergent_Hsym w (by simpa using hc)
  have hvert : VerticalIntegrable (mellin (fun x : ℝ => ((Hsym w.h x : ℝ) : ℂ))) c :=
    integrable_Ht_line w hc
  have hcont : ContinuousAt (fun x : ℝ => ((Hsym w.h x : ℝ) : ℂ)) x :=
    (Complex.continuous_ofReal.comp (contDiff_Hsym w 0).continuous).continuousAt
  have hk := mellinInv_mellin_eq c (fun x : ℝ => ((Hsym w.h x : ℝ) : ℂ)) hx hconv hvert hcont
  unfold mellinInv at hk
  rw [Complex.real_smul] at hk
  have hpi : (2 * π : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  have e : (2 * π : ℂ) * ((1 / (2 * π) : ℝ) : ℂ) = 1 := by
    push_cast
    field_simp
  rw [← hk, ← mul_assoc, e, one_mul]
  rfl

end HT

theorem Ht_decay (w : Weight) (k : ℕ) : ∃ C : ℝ, ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 2 →
    ‖Ht w.h s‖ ≤ C * (1 + |s.im|) ^ (-(k : ℝ)) := by
  obtain ⟨C, -, hC⟩ := HT.Ht_decay_strip w (a := 1 / 4) (b := 2) (by norm_num) (by norm_num) k
  exact ⟨C, hC⟩

theorem Ht_one (w : Weight) : Ht w.h 1 = (w.kap1 : ℂ) := by
  have h := kapF_Hsym w
  unfold kapF at h
  unfold Ht mellin
  simp only [sub_self, cpow_zero, one_smul]
  rw [integral_complex_ofReal, h]

theorem Ht_near (w : Weight) : ∃ C : ℝ, ∀ ε : ℂ, ‖ε‖ ≤ 1 / 2 →
    ‖Ht w.h (1 + ε) - (w.kap1 : ℂ)‖ ≤ C * ‖ε‖ := by
  set U : Set ℂ := {s | 0 < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ (Ht w.h) U :=
    fun s hs => (Ht_differentiableAt w hs).differentiableWithinAt
  have hd' : ContinuousOn (deriv (Ht w.h)) U := (hdiff.deriv hUo).continuousOn
  have hsub : Metric.closedBall (1 : ℂ) (1 / 2) ⊆ U := by
    intro s hs
    rw [Metric.mem_closedBall, dist_eq_norm] at hs
    have h1 := Complex.abs_re_le_norm (s - 1)
    rw [Complex.sub_re, Complex.one_re] at h1
    have h2 := abs_le.mp (h1.trans hs)
    show 0 < s.re
    linarith [h2.1]
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (1 : ℂ) (1 / 2)).exists_bound_of_continuousOn (hd'.mono hsub)
  refine ⟨C, fun ε hε => ?_⟩
  have h1 : (1 : ℂ) ∈ Metric.closedBall (1 : ℂ) (1 / 2) :=
    Metric.mem_closedBall_self (by norm_num)
  have h2 : (1 : ℂ) + ε ∈ Metric.closedBall (1 : ℂ) (1 / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact hε
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := Ht w.h)
    (fun s hs => Ht_differentiableAt w (hsub hs)) hC (convex_closedBall _ _) h1 h2
  rw [Ht_one, add_sub_cancel_left] at h
  exact h

theorem tsum_eq_mellin_line (w : Weight) {a : ℕ → ℂ} {c : ℝ} (hc : 0 < c)
    (ha : LSeriesSummable a (c : ℂ)) {Y : ℝ} (hY : 0 < Y) :
    ∑' M : ℕ, a M * ((Hsym w.h ((M : ℝ) / Y) : ℝ) : ℂ)
      = (1 / (2 * π) : ℂ) * ∫ t : ℝ,
          Ht w.h ((c : ℂ) + t * I) * (Y : ℂ) ^ ((c : ℂ) + t * I) * LSeries a ((c : ℂ) + t * I) := by
  set P : ℝ → ℂ := fun t => Ht w.h ((c : ℂ) + t * I) * (Y : ℂ) ^ ((c : ℂ) + t * I) with hP
  have hY0 : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have hYn : ∀ t : ℝ, ‖(Y : ℂ) ^ ((c : ℂ) + t * I)‖ = Y ^ c := fun t => by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hY]
    simp
  have hYc : Continuous (fun t : ℝ => (Y : ℂ) ^ ((c : ℂ) + t * I)) :=
    Continuous.const_cpow (by fun_prop) (Or.inl hY0)
  have hPint : Integrable P :=
    (HT.integrable_Ht_line w hc).mul_bdd (c := Y ^ c) hYc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => (hYn t).le)
  set F : ℕ → ℝ → ℂ := fun n t => LSeries.term a ((c : ℂ) + t * I) n * P t with hF
  have hF0 : F 0 = fun _ => 0 := by
    funext t
    simp [hF]

  have hFeq : ∀ n : ℕ, n ≠ 0 → ∀ t : ℝ, F n t = a n *
      ((((n : ℝ) / Y : ℝ) : ℂ) ^ (-((c : ℂ) + t * I)) • Ht w.h ((c : ℂ) + t * I)) := by
    intro n hn t
    have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hx : (0 : ℝ) ≤ (n : ℝ) / Y := (div_pos hn0 hY).le
    have hFt : F n t = a n / (n : ℂ) ^ ((c : ℂ) + t * I)
        * (Ht w.h ((c : ℂ) + t * I) * (Y : ℂ) ^ ((c : ℂ) + t * I)) := by
      simp only [hF, hP, LSeries.term_of_ne_zero hn]
    rw [hFt, smul_eq_mul]
    generalize (c : ℂ) + t * I = s
    have e1 : ((n : ℝ) : ℂ) ^ (-s) = (((n : ℝ) / Y : ℝ) : ℂ) ^ (-s) * (Y : ℂ) ^ (-s) := by
      rw [← Complex.mul_cpow_ofReal_nonneg hx hY.le]
      congr 1
      rw [← Complex.ofReal_mul]
      congr 1
      field_simp
    have hYs : (Y : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun h => hY0 h.1
    have hns : ((n : ℝ) : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      intro h
      exact absurd h.1 (by exact_mod_cast hn0.ne')
    rw [Complex.cpow_neg ((n : ℝ) : ℂ), Complex.cpow_neg (Y : ℂ)] at e1
    have e2 : (((n : ℝ) / Y : ℝ) : ℂ) ^ (-s) = (Y : ℂ) ^ s / ((n : ℝ) : ℂ) ^ s := by
      calc (((n : ℝ) / Y : ℝ) : ℂ) ^ (-s)
          = (((n : ℝ) / Y : ℝ) : ℂ) ^ (-s) * ((Y : ℂ) ^ s)⁻¹ * (Y : ℂ) ^ s := by
            rw [mul_assoc, inv_mul_cancel₀ hYs, mul_one]
        _ = (((n : ℝ) : ℂ) ^ s)⁻¹ * (Y : ℂ) ^ s := by rw [← e1]
        _ = (Y : ℂ) ^ s / ((n : ℝ) : ℂ) ^ s := by rw [div_eq_mul_inv, mul_comm]
    rw [e2]
    have hcast : ((n : ℝ) : ℂ) = (n : ℂ) := by simp
    rw [hcast] at hns ⊢
    field_simp
  have hFint : ∀ n : ℕ, Integrable (F n) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · rw [hF0]
      exact integrable_zero _ _ _
    · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      have hcont : Continuous (fun t : ℝ => LSeries.term a ((c : ℂ) + t * I) n) := by
        have e : (fun t : ℝ => LSeries.term a ((c : ℂ) + t * I) n)
            = fun t : ℝ => a n / (n : ℂ) ^ ((c : ℂ) + t * I) := by
          funext t
          rw [LSeries.term_of_ne_zero hn]
        rw [e]
        refine Continuous.div continuous_const
          (Continuous.const_cpow (by fun_prop) (Or.inl hn0)) (fun t => ?_)
        rw [Ne, Complex.cpow_eq_zero_iff]
        exact fun h => hn0 h.1
      refine hPint.bdd_mul (c := ‖LSeries.term a c n‖) hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => ?_)
      rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
      simp
  have hnorm : ∀ (n : ℕ) (t : ℝ), ‖F n t‖ = ‖LSeries.term a c n‖ * ‖P t‖ := by
    intro n t
    simp only [hF, norm_mul, LSeries.norm_term_eq]
    simp
  have hsum : Summable fun n : ℕ => ∫ t : ℝ, ‖F n t‖ := by
    have h1 : (fun n : ℕ => ∫ t : ℝ, ‖F n t‖)
        = fun n : ℕ => ‖LSeries.term a c n‖ * ∫ t : ℝ, ‖P t‖ := by
      funext n
      simp only [hnorm]
      rw [integral_const_mul]
    rw [h1]
    exact (ha.norm).mul_right _
  have hHS := integral_tsum_of_summable_integral_norm hFint hsum

  have hR : (∫ t : ℝ, ∑' n : ℕ, F n t)
      = ∫ t : ℝ, Ht w.h ((c : ℂ) + t * I) * (Y : ℂ) ^ ((c : ℂ) + t * I)
          * LSeries a ((c : ℂ) + t * I) := by
    congr 1
    funext t
    simp only [hF]
    rw [tsum_mul_right, hP, LSeries]
    ring

  have hL : ∀ n : ℕ, (∫ t : ℝ, F n t)
      = (2 * π : ℂ) * (a n * ((Hsym w.h ((n : ℝ) / Y) : ℝ) : ℂ)) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · rw [hF0]
      simp [Hsym_zero w]
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hx : (0 : ℝ) < (n : ℝ) / Y := div_pos hn0 hY
      have e : (fun t : ℝ => F n t) = fun t : ℝ => a n *
          ((((n : ℝ) / Y : ℝ) : ℂ) ^ (-((c : ℂ) + t * I)) • Ht w.h ((c : ℂ) + t * I)) :=
        funext (hFeq n hn)
      rw [e, integral_const_mul, HT.mellin_inversion_Hsym w hc hx]
      ring
  have hpi : (2 * π : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  rw [← hR, ← hHS]
  simp_rw [hL]
  rw [tsum_mul_left, ← mul_assoc, one_div_mul_cancel hpi, one_mul]

end BHB.MTP

end
end Src_BHB_MainTP_MellinH

section Src_BHB_MainTP_Dirichlet

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

noncomputable section

namespace BHB.MTP

open BHB.MT

def locp (α ν β : ℂ) (p : ℕ) (s : ℂ) : ℂ :=
  (1 - (p : ℂ) ^ (-s)) * (1 - (p : ℂ) ^ (-s - α)) * (1 - (p : ℂ) ^ (-s - ν - β))
    / (1 - (p : ℂ) ^ (-s - ν))

theorem thp_eq (α ν β : ℂ) (p : ℕ) (s : ℂ) :
    thp α ν β p s = 1 - (p : ℂ) / ((p : ℂ) - 1) * locp α ν β p s := rfl

namespace TD

theorem convolution_apply (f g : ℕ → ℂ) (n : ℕ) :
    LSeries.convolution f g n = ∑ d ∈ n.divisors, f (n / d) * g d := by
  rw [LSeries.convolution_def]
  exact Nat.sum_divisorsAntidiagonal' (fun a b => f a * g b)

end TD

theorem ash_eq_convolution (α ν β : ℂ) :
    (fun M => ash α ν β M)
      = LSeries.convolution (fun _ => (1 : ℂ)) (LSeries.convolution (fun m => (m : ℂ) ^ (-α))
          (LSeries.convolution (fun d => (μ d : ℂ) * (d : ℂ) ^ (-ν))
            (fun e => (e : ℂ) ^ (-ν - β)))) := by
  funext M
  rw [TD.convolution_apply]
  unfold ash
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [one_mul, TD.convolution_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [TD.convolution_apply]
  rfl

namespace TD

theorem term_mul_cpow (f : ℕ → ℂ) (z s : ℂ) (n : ℕ) :
    LSeries.term (fun n => f n * (n : ℂ) ^ (-z)) s n = LSeries.term f (s + z) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [LSeries.term_zero, LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn,
      Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn), Complex.cpow_neg, div_eq_mul_inv,
      div_eq_mul_inv, mul_inv]
    ring

theorem LSeries_mul_cpow (f : ℕ → ℂ) (z s : ℂ) :
    LSeries (fun n => f n * (n : ℂ) ^ (-z)) s = LSeries f (s + z) :=
  tsum_congr (term_mul_cpow f z s)

theorem LSeriesSummable_mul_cpow {f : ℕ → ℂ} {z s : ℂ} (h : LSeriesSummable f (s + z)) :
    LSeriesSummable (fun n => f n * (n : ℂ) ^ (-z)) s :=
  Summable.congr h (fun n => (term_mul_cpow f z s n).symm)

theorem LSeriesSummable_mul_real {f : ℕ → ℂ} {s : ℂ} (h : LSeriesSummable f s) {r : ℕ → ℝ}
    (hr : ∀ n, |r n| ≤ 1) : LSeriesSummable (fun n => f n * ((r n : ℝ) : ℂ)) s := by
  have hterm : ∀ n, LSeries.term (fun n => f n * ((r n : ℝ) : ℂ)) s n
      = LSeries.term f s n * ((r n : ℝ) : ℂ) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · rw [LSeries.term_zero, LSeries.term_zero, zero_mul]
    · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
      ring
  refine Summable.of_norm_bounded h.norm fun n => ?_
  rw [hterm n, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) (hr n)

abbrev X (e : ℕ) : ℕ → ℂ := fun n => (1 : DirichletCharacter ℂ e) (n : ZMod e)

theorem X_apply (e n : ℕ) : X e n = if Nat.Coprime n e then 1 else 0 := by
  by_cases h : Nat.Coprime n e
  · rw [if_pos h]
    exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n e).mpr h)
  · rw [if_neg h]
    exact MulChar.map_nonunit _ (fun hu => h ((ZMod.isUnit_iff_coprime n e).mp hu))

theorem summable_X (e : ℕ) {u : ℂ} (hu : 1 < u.re) : LSeriesSummable (X e) u :=
  DirichletCharacter.LSeriesSummable_of_one_lt_re 1 hu

theorem summable_X_mu (e : ℕ) {u : ℂ} (hu : 1 < u.re) :
    LSeriesSummable (fun n => X e n * (μ n : ℂ)) u :=
  DirichletCharacter.LSeriesSummable_mul 1 (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hu)

theorem LSeries_X {e : ℕ} (he : 1 ≤ e) {u : ℂ} (hu : 1 < u.re) :
    LSeries (X e) u = (∏ p ∈ e.primeFactors, (1 - (p : ℂ) ^ (-u))) * riemannZeta u := by
  have : NeZero e := ⟨by omega⟩
  have hu1 : u ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hu
    exact lt_irrefl _ hu
  rw [← DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hu1]
  exact (DirichletCharacter.LFunction_eq_LSeries 1 hu).symm

theorem LSeries_X_mu (e : ℕ) {u : ℂ} (hu : 1 < u.re) :
    LSeries (fun n => X e n * (μ n : ℂ)) u = (LSeries (X e) u)⁻¹ :=
  eq_inv_of_mul_eq_one_right (DirichletCharacter.LSeries.mul_mu_eq_one 1 hu)

theorem coprime_ash_eq (e : ℕ) (α ν β : ℂ) :
    (fun M => if Nat.Coprime M e then ash α ν β M else 0)
      = LSeries.convolution (X e) (LSeries.convolution (fun n => X e n * (n : ℂ) ^ (-α))
          (LSeries.convolution (fun n => X e n * (μ n : ℂ) * (n : ℂ) ^ (-ν))
            (fun n => X e n * (n : ℂ) ^ (-(ν + β))))) := by
  have h3 := DirichletCharacter.mul_convolution_distrib (1 : DirichletCharacter ℂ e)
    (fun d : ℕ => (μ d : ℂ) * (d : ℂ) ^ (-ν)) (fun n : ℕ => (n : ℂ) ^ (-ν - β))
  have h2 := DirichletCharacter.mul_convolution_distrib (1 : DirichletCharacter ℂ e)
    (fun m : ℕ => (m : ℂ) ^ (-α))
    (LSeries.convolution (fun d : ℕ => (μ d : ℂ) * (d : ℂ) ^ (-ν))
      (fun n : ℕ => (n : ℂ) ^ (-ν - β)))
  have h1 := DirichletCharacter.mul_convolution_distrib (1 : DirichletCharacter ℂ e)
    (fun _ : ℕ => (1 : ℂ))
    (LSeries.convolution (fun m : ℕ => (m : ℂ) ^ (-α))
      (LSeries.convolution (fun d : ℕ => (μ d : ℂ) * (d : ℂ) ^ (-ν))
        (fun n : ℕ => (n : ℂ) ^ (-ν - β))))
  have h0 : (fun M => if Nat.Coprime M e then ash α ν β M else 0)
      = X e * LSeries.convolution (fun _ : ℕ => (1 : ℂ))
          (LSeries.convolution (fun m : ℕ => (m : ℂ) ^ (-α))
            (LSeries.convolution (fun d : ℕ => (μ d : ℂ) * (d : ℂ) ^ (-ν))
              (fun n : ℕ => (n : ℂ) ^ (-ν - β)))) := by
    rw [← ash_eq_convolution]
    funext M
    rw [Pi.mul_apply, X_apply]
    by_cases h : Nat.Coprime M e
    · rw [if_pos h, if_pos h, one_mul]
    · rw [if_neg h, if_neg h, zero_mul]
  rw [h0, ← h1, ← h2, ← h3]
  refine LSeries.convolution_congr (fun {n} _ => ?_) (fun {n} _ => congrFun
    (LSeries.convolution_congr (fun {n} _ => ?_) (fun {n} _ => congrFun
      (LSeries.convolution_congr (fun {n} _ => ?_) (fun {n} _ => ?_)) n)) n)
  · rw [Pi.mul_apply, mul_one]
  · rw [Pi.mul_apply]
  · rw [Pi.mul_apply, mul_assoc]
  · rw [Pi.mul_apply, neg_add']

theorem re_bounds {α ν β : ℂ} (hα : ‖α‖ ≤ 1 / 16) (hν : ‖ν‖ ≤ 1 / 16) (hβ : ‖β‖ ≤ 1 / 16)
    {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    1 < s.re ∧ 1 < (s + α).re ∧ 1 < (s + ν).re ∧ 1 < (s + (ν + β)).re := by
  have h1 := abs_le.mp ((Complex.abs_re_le_norm α).trans hα)
  have h2 := abs_le.mp ((Complex.abs_re_le_norm ν).trans hν)
  have h3 := abs_le.mp ((Complex.abs_re_le_norm β).trans hβ)
  simp only [Complex.add_re]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h1.1, h2.1, h3.1]

theorem summable_coprime_ash (e : ℕ) {α ν β : ℂ} (hα : ‖α‖ ≤ 1 / 16) (hν : ‖ν‖ ≤ 1 / 16)
    (hβ : ‖β‖ ≤ 1 / 16) {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    LSeriesSummable (fun M => if Nat.Coprime M e then ash α ν β M else 0) s := by
  obtain ⟨h1, h2, h3, h4⟩ := re_bounds hα hν hβ hs
  rw [coprime_ash_eq]
  exact (summable_X e h1).convolution ((LSeriesSummable_mul_cpow (summable_X e h2)).convolution
    ((LSeriesSummable_mul_cpow (summable_X_mu e h3)).convolution
      (LSeriesSummable_mul_cpow (summable_X e h4))))

def locF (α ν β s : ℂ) : ArithmeticFunction ℂ :=
  ⟨fun e => (e : ℂ) / (φ e : ℂ) * ∏ p ∈ e.primeFactors, locp α ν β p s, by simp⟩

theorem locF_apply (α ν β s : ℂ) (e : ℕ) :
    locF α ν β s e = (e : ℂ) / (φ e : ℂ) * ∏ p ∈ e.primeFactors, locp α ν β p s := rfl

theorem isMultiplicative_locF (α ν β s : ℂ) : (locF α ν β s).IsMultiplicative := by
  refine ⟨by simp [locF_apply], ?_⟩
  intro m n h
  simp only [locF_apply, Nat.totient_mul h, Nat.cast_mul, h.primeFactors_mul,
    Finset.prod_union h.disjoint_primeFactors]
  rw [mul_div_mul_comm]
  ring

end TD

theorem LSeriesSummable_ash {α ν β : ℂ} (hα : ‖α‖ ≤ 1 / 16) (hν : ‖ν‖ ≤ 1 / 16)
    (hβ : ‖β‖ ≤ 1 / 16) {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    LSeriesSummable (fun M => ash α ν β M) s := by
  have h := TD.summable_coprime_ash 1 hα hν hβ hs
  simpa only [Nat.coprime_one_right_eq_true, if_true] using h

theorem LSeriesSummable_ash_rmean (q : ℕ) {α ν β : ℂ} (hα : ‖α‖ ≤ 1 / 16) (hν : ‖ν‖ ≤ 1 / 16)
    (hβ : ‖β‖ ≤ 1 / 16) {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    LSeriesSummable (fun M => ash α ν β M * ((rmean q M : ℝ) : ℂ)) s :=
  TD.LSeriesSummable_mul_real (LSeriesSummable_ash hα hν hβ hs) (fun M => abs_rmean_le q M)

theorem LSeries_ash_coprime {e : ℕ} (he : 1 ≤ e) {α ν β : ℂ} (hα : ‖α‖ ≤ 1 / 16)
    (hν : ‖ν‖ ≤ 1 / 16) (hβ : ‖β‖ ≤ 1 / 16) {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    LSeries (fun M => if Nat.Coprime M e then ash α ν β M else 0) s
      = Zsh α ν β s * ∏ p ∈ e.primeFactors, locp α ν β p s := by
  obtain ⟨h1, h2, h3, h4⟩ := TD.re_bounds hα hν hβ hs
  have s4 := TD.LSeriesSummable_mul_cpow (TD.summable_X e h4)
  have s3 := TD.LSeriesSummable_mul_cpow (TD.summable_X_mu e h3)
  have s2 := TD.LSeriesSummable_mul_cpow (TD.summable_X e h2)
  rw [TD.coprime_ash_eq, LSeries_convolution' (TD.summable_X e h1) (s2.convolution (s3.convolution s4)),
    LSeries_convolution' s2 (s3.convolution s4), LSeries_convolution' s3 s4,
    TD.LSeries_mul_cpow, TD.LSeries_mul_cpow, TD.LSeries_mul_cpow, TD.LSeries_X_mu e h3,
    TD.LSeries_X he h1, TD.LSeries_X he h2, TD.LSeries_X he h3, TD.LSeries_X he h4]
  unfold Zsh locp
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp only [← add_assoc, neg_add']
  ring

theorem sum_divisors_locp {q : ℕ} (hq : Squarefree q) (α ν β s : ℂ) :
    ∑ e ∈ q.divisors, ((μ e : ℝ) * ((e : ℝ) / φ e) : ℝ) * ∏ p ∈ e.primeFactors, locp α ν β p s
      = Thq α ν β q s := by
  have h := ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub_of_squarefree
    (TD.locF α ν β s) (TD.isMultiplicative_locF α ν β s) hq
  unfold Thq
  have hL : ∏ p ∈ q.primeFactors, thp α ν β p s
      = ∏ p ∈ q.primeFactors, (1 - TD.locF α ν β s p) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    rw [thp_eq, TD.locF_apply, Nat.totient_prime hp', hp'.primeFactors, Finset.prod_singleton,
      Nat.cast_sub hp'.one_le, Nat.cast_one]
  rw [hL, h]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [TD.locF_apply]
  push_cast
  ring

theorem LSeries_ash_rmean {q : ℕ} (hq : Squarefree q) {α ν β : ℂ} (hα : ‖α‖ ≤ 1 / 16)
    (hν : ‖ν‖ ≤ 1 / 16) (hβ : ‖β‖ ≤ 1 / 16) {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    LSeries (fun M => ash α ν β M * ((rmean q M : ℝ) : ℂ)) s = Zsh α ν β s * Thq α ν β q s := by
  have hterm : ∀ M : ℕ, LSeries.term (fun M => ash α ν β M * ((rmean q M : ℝ) : ℂ)) s M
      = ∑ e ∈ q.divisors, (((μ e : ℝ) * ((e : ℝ) / φ e) : ℝ) : ℂ)
          * LSeries.term (fun M => if Nat.Coprime M e then ash α ν β M else 0) s M := by
    intro M
    rcases eq_or_ne M 0 with rfl | hM
    · simp only [LSeries.term_zero, mul_zero, Finset.sum_const_zero]
    · rw [LSeries.term_of_ne_zero hM, rmean_eq_sum_divisors hq M, Complex.ofReal_sum,
        Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [LSeries.term_of_ne_zero hM]
      by_cases h : Nat.Coprime M e
      · rw [if_pos h, if_pos h]
        ring
      · rw [if_neg h, if_neg h, Complex.ofReal_zero, mul_zero, zero_div, mul_zero]
  have hsum : ∀ e ∈ q.divisors, Summable (fun M : ℕ => (((μ e : ℝ) * ((e : ℝ) / φ e) : ℝ) : ℂ)
      * LSeries.term (fun M => if Nat.Coprime M e then ash α ν β M else 0) s M) :=
    fun e _ => (TD.summable_coprime_ash e hα hν hβ hs).mul_left _
  rw [LSeries, tsum_congr hterm, Summable.tsum_finsetSum hsum, ← sum_divisors_locp hq,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
  have hL := LSeries_ash_coprime he1 hα hν hβ hs
  rw [LSeries] at hL
  rw [tsum_mul_left, hL]
  ring

end BHB.MTP
end
end Src_BHB_MainTP_Dirichlet

section Src_BHB_MainTP_ZetaBd

open MeasureTheory Complex
open scoped BigOperators Nat Real

noncomputable section

namespace BHB.MTP

namespace TB

theorem inv_sqrt_two_bounds : (7 / 10 : ℝ) ≤ 1 / Real.sqrt 2 ∧ 1 / Real.sqrt 2 ≤ 71 / 100 := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hup : Real.sqrt 2 ≤ 10 / 7 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hlo : (100 / 71 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt' (by norm_num)]
    norm_num
  constructor
  · rw [le_div_iff₀ h2]
    linarith
  · rw [div_le_iff₀ h2]
    linarith

theorem norm_prime_cpow_neg_le {p : ℕ} (hp : p.Prime) {u : ℂ} (hu : 1 / 2 ≤ u.re) :
    ‖(p : ℂ) ^ (-u)‖ ≤ 1 / Real.sqrt 2 := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re, Real.rpow_neg (Nat.cast_nonneg p),
    one_div]
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : Real.sqrt 2 ≤ (p : ℝ) ^ u.re := by
    rw [Real.sqrt_eq_rpow]
    calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) h2 (by norm_num)
      _ ≤ (p : ℝ) ^ u.re := Real.rpow_le_rpow_of_exponent_le (by linarith) hu
  exact inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) h1

theorem norm_prime_cpow_neg_lt_one {p : ℕ} (hp : p.Prime) {u : ℂ} (hu : 0 < u.re) :
    ‖(p : ℂ) ^ (-u)‖ < 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

theorem one_sub_prime_cpow_ne_zero {p : ℕ} (hp : p.Prime) {u : ℂ} (hu : 0 < u.re) :
    1 - (p : ℂ) ^ (-u) ≠ 0 := by
  intro h
  have h' : (p : ℂ) ^ (-u) = 1 := (sub_eq_zero.mp h).symm
  have hn := norm_prime_cpow_neg_lt_one hp hu
  rw [h', norm_one] at hn
  exact lt_irrefl _ hn

theorem differentiableAt_thp {p : ℕ} (hp : p.Prime) {α ν β s : ℂ} (h3 : 0 < (s + ν).re) :
    DifferentiableAt ℂ (thp α ν β p) s := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hneg : DifferentiableAt ℂ (fun s : ℂ => -s) s := differentiableAt_fun_id.fun_neg
  have e0 : DifferentiableAt ℂ (fun s : ℂ => 1 - (p : ℂ) ^ (-s)) s :=
    (differentiableAt_const _).fun_sub (hneg.const_cpow (Or.inl hp0))
  have e1 : DifferentiableAt ℂ (fun s : ℂ => 1 - (p : ℂ) ^ (-s - α)) s :=
    (differentiableAt_const _).fun_sub ((hneg.fun_sub (differentiableAt_const α)).const_cpow
      (Or.inl hp0))
  have e2 : DifferentiableAt ℂ (fun s : ℂ => 1 - (p : ℂ) ^ (-s - ν - β)) s :=
    (differentiableAt_const _).fun_sub
      (((hneg.fun_sub (differentiableAt_const ν)).fun_sub (differentiableAt_const β)).const_cpow
        (Or.inl hp0))
  have e3 : DifferentiableAt ℂ (fun s : ℂ => 1 - (p : ℂ) ^ (-s - ν)) s :=
    (differentiableAt_const _).fun_sub ((hneg.fun_sub (differentiableAt_const ν)).const_cpow
      (Or.inl hp0))
  have hne : 1 - (p : ℂ) ^ (-s - ν) ≠ 0 := by
    have := one_sub_prime_cpow_ne_zero hp h3
    rwa [show -(s + ν) = -s - ν by ring] at this
  unfold thp
  exact (differentiableAt_const _).fun_sub
    ((differentiableAt_const _).fun_mul (((e0.fun_mul e1).fun_mul e2).fun_div e3 hne))

theorem shift_facts {s z : ℂ} {δ : ℝ} (hz : ‖z‖ ≤ δ) :
    s.re - δ ≤ (s + z).re ∧ (s + z).re ≤ s.re + δ ∧ ‖s - 1‖ - δ ≤ ‖s + z - 1‖ ∧
      |(s + z).im| ≤ |s.im| + δ := by
  have hre : |z.re| ≤ δ := (Complex.abs_re_le_norm z).trans hz
  have him : |z.im| ≤ δ := (Complex.abs_im_le_norm z).trans hz
  have h1 := abs_le.mp hre
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Complex.add_re]
    linarith
  · rw [Complex.add_re]
    linarith
  · have h := norm_sub_norm_le (s - 1) (-z)
    rw [norm_neg, sub_neg_eq_add] at h
    have e : s + z - 1 = s - 1 + z := by ring
    rw [e]
    linarith
  · rw [Complex.add_im]
    exact (abs_add_le _ _).trans (by linarith)

end TB

theorem norm_one_sub_prime_cpow_le {p : ℕ} (hp : p.Prime) {u : ℂ} (hu : 1 / 2 ≤ u.re) :
    ‖1 - (p : ℂ) ^ (-u)‖ ≤ 1 + 1 / Real.sqrt 2 ∧ 1 - 1 / Real.sqrt 2 ≤ ‖1 - (p : ℂ) ^ (-u)‖ := by
  have h := TB.norm_prime_cpow_neg_le hp hu
  constructor
  · calc ‖1 - (p : ℂ) ^ (-u)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-u)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 / Real.sqrt 2 := by
          rw [norm_one]
          linarith
  · have h2 := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-u))
    rw [norm_one] at h2
    linarith

theorem norm_thp_le {p : ℕ} (hp : p.Prime) {α ν β s : ℂ} (h0 : 1 / 2 ≤ s.re)
    (h1 : 1 / 2 ≤ (s + α).re) (h2 : 1 / 2 ≤ (s + ν + β).re) (h3 : 1 / 2 ≤ (s + ν).re) :
    ‖thp α ν β p s‖ ≤ 40 := by
  obtain ⟨hc1, hc2⟩ := TB.inv_sqrt_two_bounds
  set c : ℝ := 1 / Real.sqrt 2 with hc
  have hA := (norm_one_sub_prime_cpow_le hp h0).1
  have hB := (norm_one_sub_prime_cpow_le hp h1).1
  have hC := (norm_one_sub_prime_cpow_le hp h2).1
  have hD := (norm_one_sub_prime_cpow_le hp h3).2
  rw [show -(s + α) = -s - α by ring] at hB
  rw [show -(s + ν + β) = -s - ν - β by ring] at hC
  rw [show -(s + ν) = -s - ν by ring] at hD
  rw [← hc] at hA hB hC hD
  have hDpos : 0 < ‖1 - (p : ℂ) ^ (-s - ν)‖ := by linarith

  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hfac : ‖(p : ℂ) / ((p : ℂ) - 1)‖ ≤ 2 := by
    have e : (p : ℂ) / ((p : ℂ) - 1) = (((p : ℝ) / ((p : ℝ) - 1) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) (by linarith)),
      div_le_iff₀ (by linarith)]
    linarith

  have hnum : ‖1 - (p : ℂ) ^ (-s)‖ * ‖1 - (p : ℂ) ^ (-s - α)‖ * ‖1 - (p : ℂ) ^ (-s - ν - β)‖
      ≤ (1 + c) * (1 + c) * (1 + c) :=
    mul_le_mul (mul_le_mul hA hB (norm_nonneg _) (by linarith)) hC (norm_nonneg _)
      (by nlinarith)
  have hquot : ‖(1 - (p : ℂ) ^ (-s)) * (1 - (p : ℂ) ^ (-s - α)) * (1 - (p : ℂ) ^ (-s - ν - β))
      / (1 - (p : ℂ) ^ (-s - ν))‖ ≤ (1 + c) * (1 + c) * (1 + c) / (1 - c) := by
    rw [norm_div, norm_mul, norm_mul]
    exact div_le_div₀ (by nlinarith) hnum (by linarith) hD
  have hval : (1 + c) * (1 + c) * (1 + c) / (1 - c) ≤ 39 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    have h71 : (1 + c) * (1 + c) * (1 + c) ≤ (1 + 71 / 100) * (1 + 71 / 100) * (1 + 71 / 100) :=
      mul_le_mul (mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num))
        (by linarith) (by linarith) (by norm_num)
    linarith
  unfold thp
  calc ‖1 - (p : ℂ) / ((p : ℂ) - 1) *
        ((1 - (p : ℂ) ^ (-s)) * (1 - (p : ℂ) ^ (-s - α)) * (1 - (p : ℂ) ^ (-s - ν - β))
          / (1 - (p : ℂ) ^ (-s - ν)))‖
      ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) / ((p : ℂ) - 1) *
        ((1 - (p : ℂ) ^ (-s)) * (1 - (p : ℂ) ^ (-s - α)) * (1 - (p : ℂ) ^ (-s - ν - β))
          / (1 - (p : ℂ) ^ (-s - ν)))‖ := norm_sub_le _ _
    _ ≤ 1 + 2 * ((1 + c) * (1 + c) * (1 + c) / (1 - c)) := by
        rw [norm_one, norm_mul]
        have := mul_le_mul hfac hquot (norm_nonneg _) (by norm_num)
        linarith
    _ ≤ 40 := by linarith

theorem norm_Thq_le (q : ℕ) {α ν β s : ℂ} (h0 : 1 / 2 ≤ s.re) (h1 : 1 / 2 ≤ (s + α).re)
    (h2 : 1 / 2 ≤ (s + ν + β).re) (h3 : 1 / 2 ≤ (s + ν).re) :
    ‖Thq α ν β q s‖ ≤ 40 ^ q.primeFactors.card := by
  unfold Thq
  rw [norm_prod]
  calc ∏ p ∈ q.primeFactors, ‖thp α ν β p s‖ ≤ ∏ _p ∈ q.primeFactors, (40 : ℝ) :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _)
          (fun p hp => norm_thp_le (Nat.mem_primeFactors.mp hp).1 h0 h1 h2 h3)
    _ = 40 ^ q.primeFactors.card := by rw [Finset.prod_const]

theorem differentiableAt_Thq (q : ℕ) {α ν β s : ℂ} (h3 : 0 < (s + ν).re) :
    DifferentiableAt ℂ (Thq α ν β q) s := by
  unfold Thq
  exact DifferentiableAt.fun_finsetProd
    (fun p hp => TB.differentiableAt_thp (Nat.mem_primeFactors.mp hp).1 h3)

theorem pow_omega_le (K : ℝ) {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, ∀ q : ℕ, 1 ≤ q →
    K ^ q.primeFactors.card ≤ C * (q : ℝ) ^ η := by
  set K' : ℝ := max |K| 1 with hK'
  have hK1 : 1 ≤ K' := le_max_right _ _
  have hKK : |K| ≤ K' := le_max_left _ _
  have hK0 : 0 < K' := by linarith
  set P₀ : ℕ := ⌈K' ^ (1 / η)⌉₊ with hP₀
  refine ⟨K' ^ P₀, fun q hq => ?_⟩
  have h1 : K ^ q.primeFactors.card ≤ K' ^ q.primeFactors.card := by
    calc K ^ q.primeFactors.card ≤ |K ^ q.primeFactors.card| := le_abs_self _
      _ = |K| ^ q.primeFactors.card := abs_pow _ _
      _ ≤ K' ^ q.primeFactors.card := pow_le_pow_left₀ (abs_nonneg _) hKK _

  have h2 : ∀ p ∈ q.primeFactors, K' ≤ (if p ≤ P₀ then K' else 1) * (p : ℝ) ^ η := by
    intro p hp
    have hpp := (Nat.mem_primeFactors.mp hp).1
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_le
    have hpη : 1 ≤ (p : ℝ) ^ η := Real.one_le_rpow hp1 hη.le
    split_ifs with h
    · exact le_mul_of_one_le_right hK0.le hpη
    · rw [one_mul]
      rw [not_le] at h
      have h3 : K' ^ (1 / η) ≤ p := by
        calc K' ^ (1 / η) ≤ (P₀ : ℝ) := Nat.le_ceil _
          _ ≤ p := by exact_mod_cast h.le
      calc K' = (K' ^ (1 / η)) ^ η := by
            rw [← Real.rpow_mul hK0.le, one_div, inv_mul_cancel₀ hη.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ η := Real.rpow_le_rpow (Real.rpow_nonneg hK0.le _) h3 hη.le
  have hcard : (q.primeFactors.filter (fun p => p ≤ P₀)).card ≤ P₀ := by
    calc (q.primeFactors.filter (fun p => p ≤ P₀)).card ≤ (Finset.Icc 1 P₀).card := by
          apply Finset.card_le_card
          intro p hp
          rw [Finset.mem_filter] at hp
          rw [Finset.mem_Icc]
          exact ⟨(Nat.mem_primeFactors.mp hp.1).1.one_le, hp.2⟩
      _ = P₀ := by simp
  have hprod : ∏ p ∈ q.primeFactors, (p : ℝ) ^ η ≤ (q : ℝ) ^ η := by
    rw [Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p)]
    apply Real.rpow_le_rpow (Finset.prod_nonneg fun p _ => Nat.cast_nonneg p) _ hη.le
    have h4 : ∏ p ∈ q.primeFactors, p ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr h4
  calc K ^ q.primeFactors.card ≤ K' ^ q.primeFactors.card := h1
    _ = ∏ _p ∈ q.primeFactors, K' := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ q.primeFactors, ((if p ≤ P₀ then K' else 1) * (p : ℝ) ^ η) :=
        Finset.prod_le_prod (fun _ _ => hK0.le) h2
    _ = (∏ p ∈ q.primeFactors, (if p ≤ P₀ then K' else 1)) * ∏ p ∈ q.primeFactors, (p : ℝ) ^ η :=
        Finset.prod_mul_distrib
    _ ≤ K' ^ P₀ * (q : ℝ) ^ η := by
        apply mul_le_mul _ hprod
          (Finset.prod_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
          (pow_nonneg hK0.le _)
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        exact pow_le_pow_right₀ hK1 hcard

theorem differentiableAt_Zsh (hRH : RiemannHypothesis) {α ν β s : ℂ} (hs : 1 / 2 < (s + ν).re)
    (h1 : s ≠ 1) (h2 : s + α ≠ 1) (h3 : s + ν + β ≠ 1) (h4 : s + ν ≠ 1) :
    DifferentiableAt ℂ (Zsh α ν β) s := by
  have d0 : DifferentiableAt ℂ (fun s : ℂ => riemannZeta s) s := differentiableAt_riemannZeta h1
  have d1 : DifferentiableAt ℂ (fun s : ℂ => riemannZeta (s + α)) s :=
    (differentiableAt_riemannZeta h2).comp s (differentiableAt_fun_id.fun_add (differentiableAt_const α))
  have d2 : DifferentiableAt ℂ (fun s : ℂ => riemannZeta (s + ν + β)) s :=
    (differentiableAt_riemannZeta h3).comp s
      ((differentiableAt_fun_id.fun_add (differentiableAt_const ν)).fun_add (differentiableAt_const β))
  have d3 : DifferentiableAt ℂ (fun s : ℂ => riemannZeta (s + ν)) s :=
    (differentiableAt_riemannZeta h4).comp s (differentiableAt_fun_id.fun_add (differentiableAt_const ν))
  unfold Zsh
  exact ((d0.fun_mul d1).fun_mul d2).fun_div d3 (BHB.riemannZeta_ne_zero_of_RH hRH hs)

theorem norm_inv_riemannZeta_le_strip (hRH : RiemannHypothesis) {σ₁ : ℝ} (hσ₁ : 1 / 2 < σ₁) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 < C ∧ ∀ u : ℂ, σ₁ ≤ u.re → u.re ≤ 3 → u ≠ 1 →
      ‖(riemannZeta u)⁻¹‖ ≤ C * (1 + |u.im|) ^ A := by
  obtain ⟨A, C₁, hA, hC₁, h1⟩ := BHB.norm_inv_riemannZeta_le_of_RH_halfplane hRH hσ₁
  have hK : IsCompact (Set.Icc σ₁ 3 ×ℂ Set.Icc (-2 : ℝ) 2) := isCompact_Icc.reProdIm isCompact_Icc
  have hcontK : ContinuousOn BHB.zetaInvReg (Set.Icc σ₁ 3 ×ℂ Set.Icc (-2 : ℝ) 2) := by
    apply (BHB.continuousOn_zetaInvReg hRH).mono
    intro w hw
    have := (Complex.mem_reProdIm.mp hw).1.1
    show (1 / 2 : ℝ) < w.re
    linarith
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hcontK
  have hC₀abs : 0 ≤ |C₀| := abs_nonneg _
  refine ⟨A, C₁ + 4 * |C₀| + 1, hA, by positivity, fun u hu1 hu2 hu => ?_⟩
  have habs : 0 ≤ |u.im| := abs_nonneg _
  have hpow1 : 1 ≤ (1 + |u.im|) ^ A := Real.one_le_rpow (by linarith) hA
  by_cases ht : 2 ≤ |u.im|
  · calc ‖(riemannZeta u)⁻¹‖ ≤ C₁ * |u.im| ^ A := h1 u hu1 ht
      _ ≤ C₁ * (1 + |u.im|) ^ A :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow habs (by linarith) hA) hC₁.le
      _ ≤ (C₁ + 4 * |C₀| + 1) * (1 + |u.im|) ^ A :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · rw [not_le] at ht
    have him := abs_le.mp ht.le
    have hmem : u ∈ Set.Icc σ₁ 3 ×ℂ Set.Icc (-2 : ℝ) 2 := by
      rw [Complex.mem_reProdIm]
      exact ⟨⟨hu1, hu2⟩, ⟨him.1, him.2⟩⟩
    have hb : ‖BHB.zetaInvReg u‖ ≤ |C₀| := (hC₀ u hmem).trans (le_abs_self _)
    rw [← BHB.sub_one_mul_zetaInvReg hu, norm_mul]
    have hn : ‖u - 1‖ ≤ 4 := by
      have hre : |(u - 1).re| ≤ 2 := by
        rw [Complex.sub_re, Complex.one_re, abs_le]
        constructor <;> linarith
      have him' : |(u - 1).im| ≤ 2 := by
        rw [Complex.sub_im, Complex.one_im, sub_zero]
        exact ht.le
      linarith [Complex.norm_le_abs_re_add_abs_im (u - 1)]
    calc ‖u - 1‖ * ‖BHB.zetaInvReg u‖ ≤ 4 * |C₀| :=
          mul_le_mul hn hb (norm_nonneg _) (by norm_num)
      _ ≤ (C₁ + 4 * |C₀| + 1) * 1 := by linarith
      _ ≤ (C₁ + 4 * |C₀| + 1) * (1 + |u.im|) ^ A :=
          mul_le_mul_of_nonneg_left hpow1 (by positivity)

theorem norm_riemannZeta_le_strip {u : ℂ} (h1 : 1 / 2 ≤ u.re) (h2 : u.re ≤ 3)
    (h3 : 1 / 4 ≤ ‖u - 1‖) : ‖riemannZeta u‖ ≤ 12 * (1 + |u.im|) := by
  have hpos : 0 < u.re := by linarith
  have hne : u ≠ 1 := by
    rintro rfl
    norm_num at h3
  have h := Zeta23.RvM.norm_riemannZeta_le_of_re_pos hpos hne
  have habs : 0 ≤ |u.im| := abs_nonneg _
  have ha : 1 / ‖1 - u‖ ≤ 4 := by
    rw [norm_sub_rev, div_le_iff₀ (by linarith)]
    linarith
  have hb : ‖u‖ / u.re ≤ 1 + 2 * |u.im| := by
    have hn : ‖u‖ ≤ |u.re| + |u.im| := Complex.norm_le_abs_re_add_abs_im u
    rw [abs_of_pos hpos] at hn
    rw [div_le_iff₀ hpos]
    nlinarith [mul_nonneg habs (sub_nonneg.mpr h1)]
  linarith

theorem norm_Zsh_le (hRH : RiemannHypothesis) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 8) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 < C ∧ ∀ α ν β s : ℂ, ‖α‖ ≤ η / 4 → ‖ν‖ ≤ η / 4 → ‖β‖ ≤ η / 4 →
      1 / 2 + η ≤ s.re → s.re ≤ 2 → 3 / 8 ≤ ‖s - 1‖ →
      ‖Zsh α ν β s‖ ≤ C * (1 + |s.im|) ^ A := by
  obtain ⟨A₁, C₁, hA₁, hC₁, hinv⟩ :=
    norm_inv_riemannZeta_le_strip hRH (σ₁ := 1 / 2 + 3 * η / 4) (by linarith)
  have h2A : 0 < (2 : ℝ) ^ A₁ := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨A₁ + 3, 6912 * (C₁ * 2 ^ A₁), by linarith, by positivity, ?_⟩
  intro α ν β s hα hν hβ hs1 hs2 hs3
  set X : ℝ := 1 + |s.im| with hX
  have hX1 : 1 ≤ X := by
    rw [hX]
    linarith [abs_nonneg s.im]
  have hX0 : 0 < X := by linarith

  have hνβ : ‖ν + β‖ ≤ η / 2 := (norm_add_le ν β).trans (by linarith)
  obtain ⟨a1, a2, a3, a4⟩ := TB.shift_facts (s := s) hα
  obtain ⟨b1, b2, b3, b4⟩ := TB.shift_facts (s := s) hνβ
  obtain ⟨c1, c2, c3, c4⟩ := TB.shift_facts (s := s) hν
  rw [← add_assoc] at b1 b2 b3 b4
  have z0 : ‖riemannZeta s‖ ≤ 12 * X :=
    norm_riemannZeta_le_strip (by linarith) (by linarith) (by linarith)
  have z1 : ‖riemannZeta (s + α)‖ ≤ 24 * X :=
    (norm_riemannZeta_le_strip (by linarith) (by linarith) (by linarith)).trans (by
      rw [hX]
      linarith)
  have z2 : ‖riemannZeta (s + ν + β)‖ ≤ 24 * X :=
    (norm_riemannZeta_le_strip (by linarith) (by linarith) (by linarith)).trans (by
      rw [hX]
      linarith)
  have hne : s + ν ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at c3
    linarith
  have z3 : ‖(riemannZeta (s + ν))⁻¹‖ ≤ C₁ * 2 ^ A₁ * X ^ A₁ := by
    have h := hinv (s + ν) (by linarith) (by linarith) hne
    have hle : 1 + |(s + ν).im| ≤ 2 * X := by
      rw [hX]
      linarith
    calc ‖(riemannZeta (s + ν))⁻¹‖ ≤ C₁ * (1 + |(s + ν).im|) ^ A₁ := h
      _ ≤ C₁ * (2 * X) ^ A₁ :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by linarith [abs_nonneg (s + ν).im]) hle hA₁) hC₁.le
      _ = C₁ * 2 ^ A₁ * X ^ A₁ := by
          rw [Real.mul_rpow (by norm_num) hX0.le]
          ring
  have hXpow : X ^ (A₁ + 3) = X ^ A₁ * (X * X * X) := by
    rw [Real.rpow_add hX0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  unfold Zsh
  rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul, hXpow]
  have hXA : 0 ≤ X ^ A₁ := Real.rpow_nonneg hX0.le _
  have m1 : ‖riemannZeta s‖ * ‖riemannZeta (s + α)‖ ≤ 12 * X * (24 * X) :=
    mul_le_mul z0 z1 (norm_nonneg _) (by positivity)
  have m2 : ‖riemannZeta s‖ * ‖riemannZeta (s + α)‖ * ‖riemannZeta (s + ν + β)‖
      ≤ 12 * X * (24 * X) * (24 * X) :=
    mul_le_mul m1 z2 (norm_nonneg _) (by positivity)
  calc ‖riemannZeta s‖ * ‖riemannZeta (s + α)‖ * ‖riemannZeta (s + ν + β)‖
        * ‖(riemannZeta (s + ν))⁻¹‖
      ≤ 12 * X * (24 * X) * (24 * X) * (C₁ * 2 ^ A₁ * X ^ A₁) :=
        mul_le_mul m2 z3 (norm_nonneg _) (by positivity)
    _ = 6912 * (C₁ * 2 ^ A₁) * (X ^ A₁ * (X * X * X)) := by ring

end BHB.MTP
end
end Src_BHB_MainTP_ZetaBd

section Src_BHB_MainTP_Square

open MeasureTheory Complex
open scoped BigOperators Nat Real

noncomputable section

namespace BHB.MTP

theorem norm_ge_of_mem_sqBdy {r : ℝ} {ε : ℂ} (h : ε ∈ sqBdy r) : r ≤ ‖ε‖ := by
  have h' : max |ε.re| |ε.im| = r := h
  rw [← h']
  exact max_le (Complex.abs_re_le_norm ε) (Complex.abs_im_le_norm ε)

theorem norm_le_of_mem_sqBdy {r : ℝ} {ε : ℂ} (h : ε ∈ sqBdy r) : ‖ε‖ ≤ 3 / 2 * r := by
  have h' : max |ε.re| |ε.im| = r := h
  have h1 : |ε.re| ≤ r := h' ▸ le_max_left _ _
  have h2 : |ε.im| ≤ r := h' ▸ le_max_right _ _
  have hr : 0 ≤ r := (abs_nonneg _).trans h1
  have h3 : ‖ε‖ ^ 2 ≤ (3 / 2 * r) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have a1 : ε.re * ε.re ≤ r * r := by
      have := mul_self_le_mul_self (abs_nonneg _) h1
      rwa [abs_mul_abs_self] at this
    have a2 : ε.im * ε.im ≤ r * r := by
      have := mul_self_le_mul_self (abs_nonneg _) h2
      rwa [abs_mul_abs_self] at this
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h3

theorem bottom_mem_sqBdy {r x : ℝ} (hx : |x| ≤ r) : (x : ℂ) + ((-r : ℝ) : ℂ) * I ∈ sqBdy r := by
  have hr : 0 ≤ r := (abs_nonneg _).trans hx
  change max |((x : ℂ) + ((-r : ℝ) : ℂ) * I).re| |((x : ℂ) + ((-r : ℝ) : ℂ) * I).im| = r
  simp [abs_of_nonneg hr, hx]

theorem top_mem_sqBdy {r x : ℝ} (hx : |x| ≤ r) : (x : ℂ) + (r : ℂ) * I ∈ sqBdy r := by
  have hr : 0 ≤ r := (abs_nonneg _).trans hx
  change max |((x : ℂ) + (r : ℂ) * I).re| |((x : ℂ) + (r : ℂ) * I).im| = r
  simp [abs_of_nonneg hr, hx]

theorem right_mem_sqBdy {r y : ℝ} (hy : |y| ≤ r) : (r : ℂ) + (y : ℂ) * I ∈ sqBdy r := by
  have hr : 0 ≤ r := (abs_nonneg _).trans hy
  change max |((r : ℂ) + (y : ℂ) * I).re| |((r : ℂ) + (y : ℂ) * I).im| = r
  simp [abs_of_nonneg hr, hy]

theorem left_mem_sqBdy {r y : ℝ} (hy : |y| ≤ r) : ((-r : ℝ) : ℂ) + (y : ℂ) * I ∈ sqBdy r := by
  have hr : 0 ≤ r := (abs_nonneg _).trans hy
  change max |(((-r : ℝ) : ℂ) + (y : ℂ) * I).re| |(((-r : ℝ) : ℂ) + (y : ℂ) * I).im| = r
  simp [abs_of_nonneg hr, hy]

theorem SQ.ne_zero_of_mem_sqBdy {r : ℝ} (hr : 0 < r) {ε : ℂ} (h : ε ∈ sqBdy r) : ε ≠ 0 := by
  intro h0
  have := norm_ge_of_mem_sqBdy h
  rw [h0, norm_zero] at this
  linarith

theorem sqInt_eq_rectangleIntegral (r : ℝ) (f : ℂ → ℂ) :
    sqInt r f = RectangleIntegral f (-(r : ℂ) - r * I) (r + r * I) := by
  unfold sqInt RectangleIntegral HIntegral VIntegral
  simp [smul_eq_mul]

theorem abs_le_of_mem_uIcc {r x : ℝ} (hr : 0 ≤ r) (hx : x ∈ Set.uIcc (-r) r) : |x| ≤ r := by
  rw [Set.uIcc_of_le (by linarith)] at hx
  exact abs_le.mpr hx

theorem abs_le_of_mem_uIoc {r x : ℝ} (hr : 0 ≤ r) (hx : x ∈ Set.uIoc (-r) r) : |x| ≤ r := by
  rw [Set.uIoc_of_le (by linarith)] at hx
  exact abs_le.mpr ⟨hx.1.le, hx.2⟩

theorem sqInt_congr {r : ℝ} (hr : 0 ≤ r) {f g : ℂ → ℂ} (h : ∀ ε ∈ sqBdy r, f ε = g ε) :
    sqInt r f = sqInt r g := by
  unfold sqInt
  rw [intervalIntegral.integral_congr fun x hx =>
      h _ (bottom_mem_sqBdy (abs_le_of_mem_uIcc hr hx)),
    intervalIntegral.integral_congr fun x hx => h _ (top_mem_sqBdy (abs_le_of_mem_uIcc hr hx)),
    intervalIntegral.integral_congr fun x hx => h _ (right_mem_sqBdy (abs_le_of_mem_uIcc hr hx)),
    intervalIntegral.integral_congr fun x hx => h _ (left_mem_sqBdy (abs_le_of_mem_uIcc hr hx))]

theorem norm_sqInt_le {r : ℝ} (hr : 0 ≤ r) {f : ℂ → ℂ} {B : ℝ} (h : ∀ ε ∈ sqBdy r, ‖f ε‖ ≤ B) :
    ‖sqInt r f‖ ≤ 8 * r * B := by
  have e : |r - -r| = 2 * r := by
    rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]
    ring
  have b1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -r) (b := r) (C := B)
    (f := fun x : ℝ => f ((x : ℂ) + ((-r : ℝ) : ℂ) * I))
    (fun x hx => h _ (bottom_mem_sqBdy (abs_le_of_mem_uIoc hr hx)))
  have b2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -r) (b := r) (C := B)
    (f := fun x : ℝ => f ((x : ℂ) + (r : ℂ) * I))
    (fun x hx => h _ (top_mem_sqBdy (abs_le_of_mem_uIoc hr hx)))
  have b3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -r) (b := r) (C := B)
    (f := fun y : ℝ => f ((r : ℂ) + (y : ℂ) * I))
    (fun x hx => h _ (right_mem_sqBdy (abs_le_of_mem_uIoc hr hx)))
  have b4 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -r) (b := r) (C := B)
    (f := fun y : ℝ => f (((-r : ℝ) : ℂ) + (y : ℂ) * I))
    (fun x hx => h _ (left_mem_sqBdy (abs_le_of_mem_uIoc hr hx)))
  rw [e] at b1 b2 b3 b4
  unfold sqInt
  have n3 : ‖I * ∫ y in (-r)..r, f ((r : ℂ) + (y : ℂ) * I)‖
      = ‖∫ y in (-r)..r, f ((r : ℂ) + (y : ℂ) * I)‖ := by
    rw [norm_mul, Complex.norm_I, one_mul]
  have n4 : ‖I * ∫ y in (-r)..r, f (((-r : ℝ) : ℂ) + (y : ℂ) * I)‖
      = ‖∫ y in (-r)..r, f (((-r : ℝ) : ℂ) + (y : ℂ) * I)‖ := by
    rw [norm_mul, Complex.norm_I, one_mul]
  have t1 := norm_sub_le
    ((∫ x in (-r)..r, f ((x : ℂ) + ((-r : ℝ) : ℂ) * I)) - (∫ x in (-r)..r, f ((x : ℂ) + (r : ℂ) * I))
      + I * (∫ y in (-r)..r, f ((r : ℂ) + (y : ℂ) * I)))
    (I * (∫ y in (-r)..r, f (((-r : ℝ) : ℂ) + (y : ℂ) * I)))
  have t2 := norm_add_le
    ((∫ x in (-r)..r, f ((x : ℂ) + ((-r : ℝ) : ℂ) * I)) - (∫ x in (-r)..r, f ((x : ℂ) + (r : ℂ) * I)))
    (I * (∫ y in (-r)..r, f ((r : ℂ) + (y : ℂ) * I)))
  have t3 := norm_sub_le
    (∫ x in (-r)..r, f ((x : ℂ) + ((-r : ℝ) : ℂ) * I)) (∫ x in (-r)..r, f ((x : ℂ) + (r : ℂ) * I))
  rw [n4] at t1
  rw [n3] at t2
  linarith

theorem sqInt_const_mul (r : ℝ) (c : ℂ) (f : ℂ → ℂ) :
    sqInt r (fun ε => c * f ε) = c * sqInt r f := by
  unfold sqInt
  simp only [intervalIntegral.integral_const_mul]
  ring

namespace SQ

theorem continuousOn_bottom {r : ℝ} (hr : 0 ≤ r) {f : ℂ → ℂ} (hf : ContinuousOn f (sqBdy r)) :
    ContinuousOn (fun x : ℝ => f ((x : ℂ) + ((-r : ℝ) : ℂ) * I)) (Set.uIcc (-r) r) :=
  hf.comp (by fun_prop) fun _ hx => bottom_mem_sqBdy (abs_le_of_mem_uIcc hr hx)

theorem continuousOn_top {r : ℝ} (hr : 0 ≤ r) {f : ℂ → ℂ} (hf : ContinuousOn f (sqBdy r)) :
    ContinuousOn (fun x : ℝ => f ((x : ℂ) + (r : ℂ) * I)) (Set.uIcc (-r) r) :=
  hf.comp (by fun_prop) fun _ hx => top_mem_sqBdy (abs_le_of_mem_uIcc hr hx)

theorem continuousOn_right {r : ℝ} (hr : 0 ≤ r) {f : ℂ → ℂ} (hf : ContinuousOn f (sqBdy r)) :
    ContinuousOn (fun y : ℝ => f ((r : ℂ) + (y : ℂ) * I)) (Set.uIcc (-r) r) :=
  hf.comp (by fun_prop) fun _ hx => right_mem_sqBdy (abs_le_of_mem_uIcc hr hx)

theorem continuousOn_left {r : ℝ} (hr : 0 ≤ r) {f : ℂ → ℂ} (hf : ContinuousOn f (sqBdy r)) :
    ContinuousOn (fun y : ℝ => f (((-r : ℝ) : ℂ) + (y : ℂ) * I)) (Set.uIcc (-r) r) :=
  hf.comp (by fun_prop) fun _ hx => left_mem_sqBdy (abs_le_of_mem_uIcc hr hx)

end SQ

theorem sqInt_add {r : ℝ} (hr : 0 ≤ r) {f g : ℂ → ℂ} (hf : ContinuousOn f (sqBdy r))
    (hg : ContinuousOn g (sqBdy r)) : sqInt r (fun ε => f ε + g ε) = sqInt r f + sqInt r g := by
  unfold sqInt
  rw [intervalIntegral.integral_add (SQ.continuousOn_bottom hr hf).intervalIntegrable
      (SQ.continuousOn_bottom hr hg).intervalIntegrable,
    intervalIntegral.integral_add (SQ.continuousOn_top hr hf).intervalIntegrable
      (SQ.continuousOn_top hr hg).intervalIntegrable,
    intervalIntegral.integral_add (SQ.continuousOn_right hr hf).intervalIntegrable
      (SQ.continuousOn_right hr hg).intervalIntegrable,
    intervalIntegral.integral_add (SQ.continuousOn_left hr hf).intervalIntegrable
      (SQ.continuousOn_left hr hg).intervalIntegrable]
  ring

theorem sqInt_sub {r : ℝ} (hr : 0 ≤ r) {f g : ℂ → ℂ} (hf : ContinuousOn f (sqBdy r))
    (hg : ContinuousOn g (sqBdy r)) : sqInt r (fun ε => f ε - g ε) = sqInt r f - sqInt r g := by
  unfold sqInt
  rw [intervalIntegral.integral_sub (SQ.continuousOn_bottom hr hf).intervalIntegrable
      (SQ.continuousOn_bottom hr hg).intervalIntegrable,
    intervalIntegral.integral_sub (SQ.continuousOn_top hr hf).intervalIntegrable
      (SQ.continuousOn_top hr hg).intervalIntegrable,
    intervalIntegral.integral_sub (SQ.continuousOn_right hr hf).intervalIntegrable
      (SQ.continuousOn_right hr hg).intervalIntegrable,
    intervalIntegral.integral_sub (SQ.continuousOn_left hr hf).intervalIntegrable
      (SQ.continuousOn_left hr hg).intervalIntegrable]
  ring

theorem SQ.sqInt_zero (r : ℝ) : sqInt r (fun _ => 0) = 0 := by
  simp [sqInt]

theorem sqInt_finset_sum {r : ℝ} (hr : 0 ≤ r) {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) (sqBdy r)) :
    sqInt r (fun ε => ∑ i ∈ s, f i ε) = ∑ i ∈ s, sqInt r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [SQ.sqInt_zero]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, ContinuousOn (f i) (sqBdy r) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum : ContinuousOn (fun ε => ∑ i ∈ s, f i ε) (sqBdy r) := continuousOn_finsetSum s hs
    simp only [Finset.sum_insert ha]
    rw [sqInt_add hr (hf a (Finset.mem_insert_self a s)) hsum, ih hs]

namespace SQ

theorem continuousOn_inv_pow_sqBdy {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ContinuousOn (fun ε : ℂ => (ε ^ n)⁻¹) (sqBdy r) :=
  ContinuousOn.inv₀ (by fun_prop) fun _ hε => pow_ne_zero _ (ne_zero_of_mem_sqBdy hr hε)

theorem continuousOn_exp_div_pow_sqBdy {r : ℝ} (hr : 0 < r) (a : ℂ) (n : ℕ) :
    ContinuousOn (fun ε : ℂ => exp (a * ε) / ε ^ n) (sqBdy r) :=
  ContinuousOn.div (by fun_prop) (by fun_prop)
    fun _ hε => pow_ne_zero _ (ne_zero_of_mem_sqBdy hr hε)

theorem sqInt_eq_zero_of_hasDerivAt {r : ℝ} (hr : 0 ≤ r) {F f : ℂ → ℂ}
    (hF : ∀ ε ∈ sqBdy r, HasDerivAt F (f ε) ε) (hf : ContinuousOn f (sqBdy r)) :
    sqInt r f = 0 := by
  have hH : ∀ (c : ℂ) (x : ℝ), HasDerivAt (fun x : ℝ => (x : ℂ) + c) 1 x := fun c x => by
    simpa using ((hasDerivAt_id x).ofReal_comp).add_const c
  have hV : ∀ (c : ℂ) (y : ℝ), HasDerivAt (fun y : ℝ => c + (y : ℂ) * I) I y := fun c y => by
    simpa using (((hasDerivAt_id y).ofReal_comp).mul_const I).const_add c
  have e1 : ∫ x in (-r)..r, f ((x : ℂ) + ((-r : ℝ) : ℂ) * I)
      = F ((r : ℂ) + ((-r : ℝ) : ℂ) * I) - F (((-r : ℝ) : ℂ) + ((-r : ℝ) : ℂ) * I) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => F ((x : ℂ) + ((-r : ℝ) : ℂ) * I))
    · intro x hx
      have h1 := hF _ (bottom_mem_sqBdy (abs_le_of_mem_uIcc hr hx))
      exact (h1.scomp x (hH _ x)).congr_deriv (one_smul _ _)
    · exact (continuousOn_bottom hr hf).intervalIntegrable
  have e2 : ∫ x in (-r)..r, f ((x : ℂ) + (r : ℂ) * I)
      = F ((r : ℂ) + (r : ℂ) * I) - F (((-r : ℝ) : ℂ) + (r : ℂ) * I) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => F ((x : ℂ) + (r : ℂ) * I))
    · intro x hx
      have h1 := hF _ (top_mem_sqBdy (abs_le_of_mem_uIcc hr hx))
      exact (h1.scomp x (hH _ x)).congr_deriv (one_smul _ _)
    · exact (continuousOn_top hr hf).intervalIntegrable
  have e3 : I * ∫ y in (-r)..r, f ((r : ℂ) + (y : ℂ) * I)
      = F ((r : ℂ) + (r : ℂ) * I) - F ((r : ℂ) + ((-r : ℝ) : ℂ) * I) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => F ((r : ℂ) + (y : ℂ) * I))
    · intro y hy
      have h1 := hF _ (right_mem_sqBdy (abs_le_of_mem_uIcc hr hy))
      exact (h1.scomp y (hV _ y)).congr_deriv (smul_eq_mul _ _)
    · exact (continuousOn_const.mul (continuousOn_right hr hf)).intervalIntegrable
  have e4 : I * ∫ y in (-r)..r, f (((-r : ℝ) : ℂ) + (y : ℂ) * I)
      = F (((-r : ℝ) : ℂ) + (r : ℂ) * I) - F (((-r : ℝ) : ℂ) + ((-r : ℝ) : ℂ) * I) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => F (((-r : ℝ) : ℂ) + (y : ℂ) * I))
    · intro y hy
      have h1 := hF _ (left_mem_sqBdy (abs_le_of_mem_uIcc hr hy))
      exact (h1.scomp y (hV _ y)).congr_deriv (smul_eq_mul _ _)
    · exact (continuousOn_const.mul (continuousOn_left hr hf)).intervalIntegrable
  unfold sqInt
  rw [e1, e2, e3, e4]
  ring

end SQ

theorem sqInt_inv_pow {r : ℝ} (hr : 0 < r) (n : ℕ) :
    sqInt r (fun ε => (ε ^ (n + 1))⁻¹) = if n = 0 then 2 * π * I else 0 := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    rw [if_pos rfl, sqInt_eq_rectangleIntegral]
    have e : (fun ε : ℂ => (ε ^ (0 + 1))⁻¹) = fun s : ℂ => (1 : ℂ) / s := by
      funext s
      simp
    rw [e, ResidueTheoremAtOrigin' (by simpa using hr) (by simpa using hr) (by simpa using hr)
      (by simpa using hr)]
    ring
  · rw [if_neg hpos.ne']
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    apply SQ.sqInt_eq_zero_of_hasDerivAt hr.le
      (F := fun ε : ℂ => -((m + 1 : ℕ) : ℂ)⁻¹ * (ε ^ (m + 1))⁻¹)
    · intro ε hε
      have hε0 : ε ≠ 0 := SQ.ne_zero_of_mem_sqBdy hr hε
      have hm : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      have h1 := ((hasDerivAt_pow (m + 1) ε).inv (pow_ne_zero _ hε0)).const_mul
        (-((m + 1 : ℕ) : ℂ)⁻¹)
      refine h1.congr_deriv ?_
      simp only [Nat.add_sub_cancel]
      field_simp
      ring
    · exact SQ.continuousOn_inv_pow_sqBdy hr _

theorem sqInt_eq_zero_of_differentiable {r : ℝ} (hr : 0 ≤ r) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    sqInt r f = 0 := by
  have _ := hr
  rw [sqInt_eq_rectangleIntegral]
  exact HolomorphicOn.vanishesOnRectangle (U := Set.univ) hf.differentiableOn (Set.subset_univ _)

theorem sqInt_exp_div_pow {r : ℝ} (hr : 0 < r) (a : ℂ) (n : ℕ) :
    sqInt r (fun ε => exp (a * ε) / ε ^ (n + 1)) = 2 * π * I * (a ^ n / (n ! : ℂ)) := by
  induction n with
  | zero =>

    have hd : Differentiable ℂ (dslope (fun z : ℂ => exp (a * z)) 0) := by
      have h := (Complex.differentiableOn_dslope (c := (0 : ℂ)) (s := Set.univ) Filter.univ_mem
        (f := fun z : ℂ => exp (a * z))).mpr
        (by fun_prop : Differentiable ℂ fun z : ℂ => exp (a * z)).differentiableOn
      exact differentiableOn_univ.mp h
    have e : sqInt r (fun ε => exp (a * ε) / ε ^ (0 + 1))
        = sqInt r (fun ε => (ε ^ (0 + 1))⁻¹ + dslope (fun z : ℂ => exp (a * z)) 0 ε) := by
      apply sqInt_congr hr.le
      intro ε hε
      have hε0 : ε ≠ 0 := SQ.ne_zero_of_mem_sqBdy hr hε
      rw [dslope_of_ne _ hε0, slope_def_field]
      simp only [mul_zero, Complex.exp_zero, sub_zero, zero_add, pow_one]
      field_simp
      ring
    rw [e, sqInt_add hr.le (SQ.continuousOn_inv_pow_sqBdy hr _) hd.continuous.continuousOn,
      sqInt_inv_pow hr 0, sqInt_eq_zero_of_differentiable hr.le hd]
    simp
  | succ n ih =>
    have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n

    have hD : sqInt r (fun ε => a / ((n + 1 : ℕ) : ℂ) * (exp (a * ε) / ε ^ (n + 1))
        - exp (a * ε) / ε ^ (n + 1 + 1)) = 0 := by
      apply SQ.sqInt_eq_zero_of_hasDerivAt hr.le
        (F := fun ε : ℂ => ((n + 1 : ℕ) : ℂ)⁻¹ * (exp (a * ε) / ε ^ (n + 1)))
      · intro ε hε
        have hε0 : ε ≠ 0 := SQ.ne_zero_of_mem_sqBdy hr hε
        have h1 : HasDerivAt (fun ε : ℂ => exp (a * ε)) (exp (a * ε) * a) ε := by
          simpa using ((hasDerivAt_id ε).const_mul a).cexp
        have h2 := ((h1.div (hasDerivAt_pow (n + 1) ε) (pow_ne_zero _ hε0)).const_mul
          (((n + 1 : ℕ) : ℂ)⁻¹))
        refine h2.congr_deriv ?_
        simp only [Nat.add_sub_cancel]
        field_simp
        ring
      · exact (continuousOn_const.mul (SQ.continuousOn_exp_div_pow_sqBdy hr a _)).sub
          (SQ.continuousOn_exp_div_pow_sqBdy hr a _)
    have hc1 : ContinuousOn (fun ε : ℂ => a / ((n + 1 : ℕ) : ℂ) * (exp (a * ε) / ε ^ (n + 1)))
        (sqBdy r) := continuousOn_const.mul (SQ.continuousOn_exp_div_pow_sqBdy hr a _)
    rw [sqInt_sub hr.le hc1 (SQ.continuousOn_exp_div_pow_sqBdy hr a _), sqInt_const_mul, ih,
      sub_eq_zero] at hD
    rw [← hD, Nat.factorial_succ]
    push_cast
    field_simp
    ring

theorem sqInt_exp_Xi {r : ℝ} (hr : 0 < r) {ly : ℝ} (hly : ly ≠ 0) (L₀ : ℝ) :
    (2 * π * I)⁻¹ * sqInt r (fun ε => exp (ε * (L₀ : ℂ)) * Xi ly ε) = (leadPoly L₀ ly : ℂ) := by
  have hc := fun n : ℕ => SQ.continuousOn_exp_div_pow_sqBdy hr (L₀ : ℂ) n
  have e : (fun ε : ℂ => exp (ε * (L₀ : ℂ)) * Xi ly ε)
      = fun ε : ℂ => (13 / 4 : ℂ) / ly * (exp ((L₀ : ℂ) * ε) / ε ^ (4 + 1))
        + (1 / 2 : ℂ) * (exp ((L₀ : ℂ) * ε) / ε ^ (3 + 1))
        - (19 / 120 : ℂ) * ly * (exp ((L₀ : ℂ) * ε) / ε ^ (2 + 1))
        - (49 / 288 : ℂ) * ly ^ 2 * (exp ((L₀ : ℂ) * ε) / ε ^ (1 + 1)) := by
    funext ε
    unfold Xi
    rw [mul_comm ε (L₀ : ℂ)]
    ring
  have h1 : ContinuousOn (fun ε : ℂ => (13 / 4 : ℂ) / ly * (exp ((L₀ : ℂ) * ε) / ε ^ (4 + 1)))
      (sqBdy r) := continuousOn_const.mul (hc (4 + 1))
  have h2 : ContinuousOn (fun ε : ℂ => (1 / 2 : ℂ) * (exp ((L₀ : ℂ) * ε) / ε ^ (3 + 1)))
      (sqBdy r) := continuousOn_const.mul (hc (3 + 1))
  have h3 : ContinuousOn (fun ε : ℂ => (19 / 120 : ℂ) * ly * (exp ((L₀ : ℂ) * ε) / ε ^ (2 + 1)))
      (sqBdy r) := continuousOn_const.mul (hc (2 + 1))
  have h4 : ContinuousOn (fun ε : ℂ => (49 / 288 : ℂ) * ly ^ 2 * (exp ((L₀ : ℂ) * ε) / ε ^ (1 + 1)))
      (sqBdy r) := continuousOn_const.mul (hc (1 + 1))
  have h12 : ContinuousOn (fun ε : ℂ => (13 / 4 : ℂ) / ly * (exp ((L₀ : ℂ) * ε) / ε ^ (4 + 1))
      + (1 / 2 : ℂ) * (exp ((L₀ : ℂ) * ε) / ε ^ (3 + 1))) (sqBdy r) := h1.add h2
  have h123 : ContinuousOn (fun ε : ℂ => (13 / 4 : ℂ) / ly * (exp ((L₀ : ℂ) * ε) / ε ^ (4 + 1))
      + (1 / 2 : ℂ) * (exp ((L₀ : ℂ) * ε) / ε ^ (3 + 1))
      - (19 / 120 : ℂ) * ly * (exp ((L₀ : ℂ) * ε) / ε ^ (2 + 1))) (sqBdy r) := h12.sub h3
  rw [e, sqInt_sub hr.le h123 h4, sqInt_sub hr.le h12 h3,
    sqInt_add hr.le h1 h2, sqInt_const_mul, sqInt_const_mul, sqInt_const_mul, sqInt_const_mul,
    sqInt_exp_div_pow hr, sqInt_exp_div_pow hr, sqInt_exp_div_pow hr, sqInt_exp_div_pow hr]
  have hπ : (2 * π * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hly' : (ly : ℂ) ≠ 0 := by exact_mod_cast hly
  unfold leadPoly
  simp only [Nat.factorial]
  push_cast
  field_simp
  ring

namespace SQ

theorem isCompact_polyD (ρ : ℝ) : IsCompact (polyD ρ) := by
  have e : polyD ρ = Metric.closedBall (0 : ℂ) ρ ×ˢ Metric.closedBall (0 : ℂ) ρ ×ˢ
      Metric.closedBall (0 : ℂ) ρ ×ˢ Metric.closedBall (0 : ℂ) ρ := by
    ext x
    simp [polyD]
  rw [e]
  exact (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))

theorem continuousOn_intervalIntegral {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {s : Set X} (hs : IsCompact s) {a b : ℝ} (hab : a ≤ b) {G : ℝ → X → ℂ}
    (hG : ContinuousOn (fun p : ℝ × X => G p.1 p.2) (Set.Icc a b ×ˢ s)) :
    ContinuousOn (fun x => ∫ t in a..b, G t x) s := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hs).exists_bound_of_continuousOn hG
  simp only [intervalIntegral.integral_of_le hab]
  apply MeasureTheory.continuousOn_of_dominated (bound := fun _ => M)
  · intro x hx
    have h : ContinuousOn (fun t => G t x) (Set.Ioc a b) :=
      hG.comp (by fun_prop : Continuous fun t : ℝ => (t, x)).continuousOn
        (fun t ht => ⟨Set.Ioc_subset_Icc_self ht, hx⟩)
    exact h.aestronglyMeasurable measurableSet_Ioc
  · intro x hx
    exact (ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun t ht => hM (t, x) ⟨Set.Ioc_subset_Icc_self ht, hx⟩)
  · exact integrableOn_const (by simp)
  · exact (ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun t ht =>
        hG.comp (by fun_prop : Continuous fun x : X => (t, x)).continuousOn
          (fun x hx => ⟨Set.Ioc_subset_Icc_self ht, hx⟩))

theorem cc_intervalIntegral {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) {a b : ℝ} (hab : a ≤ b) {G : ℝ → ℂ → ℂ}
    (hG : ContinuousOn (fun p : ℝ × ℂ => G p.1 p.2) (Set.Icc a b ×ˢ Metric.sphere (0 : ℂ) ρ)) :
    cc ρ n (fun z => ∫ t in a..b, G t z) = ∫ t in a..b, cc ρ n (G t) := by
  unfold cc circleIntegral
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have e : ∀ θ : ℝ, deriv (circleMap 0 ρ) θ •
        ((∫ t in a..b, G t (circleMap 0 ρ θ)) / circleMap 0 ρ θ ^ (n + 1))
      = ∫ t in a..b, deriv (circleMap 0 ρ) θ • (G t (circleMap 0 ρ θ) / circleMap 0 ρ θ ^ (n + 1)) := by
    intro θ
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_div]
  simp only [e]
  apply intervalIntegral_intervalIntegral_swap
  have hπ : (0 : ℝ) ≤ 2 * π := by positivity
  rw [Set.uIoc_of_le hπ, Set.uIoc_of_le hab]
  have hcont : ContinuousOn (Function.uncurry fun (θ t : ℝ) =>
      deriv (circleMap 0 ρ) θ • (G t (circleMap 0 ρ θ) / circleMap 0 ρ θ ^ (n + 1)))
      (Set.Icc 0 (2 * π) ×ˢ Set.Icc a b) := by
    have hd : deriv (circleMap 0 ρ) = fun θ => circleMap 0 ρ θ * I := by
      funext θ
      exact deriv_circleMap 0 ρ θ
    rw [hd]
    have h1 : ContinuousOn (fun p : ℝ × ℝ => G p.2 (circleMap 0 ρ p.1))
        (Set.Icc 0 (2 * π) ×ˢ Set.Icc a b) :=
      hG.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.2, circleMap 0 ρ p.1)).continuousOn
        (fun p hp => ⟨hp.2, circleMap_mem_sphere 0 hρ.le p.1⟩)
    have h2 : Continuous fun p : ℝ × ℝ => circleMap 0 ρ p.1 :=
      (continuous_circleMap 0 ρ).comp continuous_fst
    have h3 : ContinuousOn (fun p : ℝ × ℝ => G p.2 (circleMap 0 ρ p.1) / circleMap 0 ρ p.1 ^ (n + 1))
        (Set.Icc 0 (2 * π) ×ˢ Set.Icc a b) :=
      h1.div (h2.pow _).continuousOn fun p _ => pow_ne_zero _ (circleMap_ne_center hρ.ne')
    exact ((h2.mul continuous_const).continuousOn).smul h3
  exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

theorem cc_sqInt {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 ≤ r) (n : ℕ) {K : ℂ → ℂ → ℂ}
    (hK : ContinuousOn (fun x : ℂ × ℂ => K x.1 x.2) (sqBdy r ×ˢ Metric.sphere (0 : ℂ) ρ)) :
    cc ρ n (fun z => sqInt r (fun ε => K ε z)) = sqInt r (fun ε => cc ρ n (K ε)) := by
  have hrr : -r ≤ r := by linarith
  have hS := isCompact_sphere (0 : ℂ) ρ
  have c1 : ContinuousOn (fun p : ℝ × ℂ => K ((p.1 : ℂ) + ((-r : ℝ) : ℂ) * I) p.2)
      (Set.Icc (-r) r ×ˢ Metric.sphere (0 : ℂ) ρ) :=
    hK.comp (by fun_prop : Continuous fun p : ℝ × ℂ => ((p.1 : ℂ) + ((-r : ℝ) : ℂ) * I, p.2)).continuousOn
      (fun p hp => ⟨bottom_mem_sqBdy (abs_le.mpr hp.1), hp.2⟩)
  have c2 : ContinuousOn (fun p : ℝ × ℂ => K ((p.1 : ℂ) + (r : ℂ) * I) p.2)
      (Set.Icc (-r) r ×ˢ Metric.sphere (0 : ℂ) ρ) :=
    hK.comp (by fun_prop : Continuous fun p : ℝ × ℂ => ((p.1 : ℂ) + (r : ℂ) * I, p.2)).continuousOn
      (fun p hp => ⟨top_mem_sqBdy (abs_le.mpr hp.1), hp.2⟩)
  have c3 : ContinuousOn (fun p : ℝ × ℂ => K ((r : ℂ) + (p.1 : ℂ) * I) p.2)
      (Set.Icc (-r) r ×ˢ Metric.sphere (0 : ℂ) ρ) :=
    hK.comp (by fun_prop : Continuous fun p : ℝ × ℂ => ((r : ℂ) + (p.1 : ℂ) * I, p.2)).continuousOn
      (fun p hp => ⟨right_mem_sqBdy (abs_le.mpr hp.1), hp.2⟩)
  have c4 : ContinuousOn (fun p : ℝ × ℂ => K (((-r : ℝ) : ℂ) + (p.1 : ℂ) * I) p.2)
      (Set.Icc (-r) r ×ˢ Metric.sphere (0 : ℂ) ρ) :=
    hK.comp (by fun_prop : Continuous fun p : ℝ × ℂ => (((-r : ℝ) : ℂ) + (p.1 : ℂ) * I, p.2)).continuousOn
      (fun p hp => ⟨left_mem_sqBdy (abs_le.mpr hp.1), hp.2⟩)
  have s1 : ContinuousOn (fun z => ∫ x in (-r)..r, K ((x : ℂ) + ((-r : ℝ) : ℂ) * I) z)
      (Metric.sphere (0 : ℂ) ρ) := continuousOn_intervalIntegral hS hrr c1
  have s2 : ContinuousOn (fun z => ∫ x in (-r)..r, K ((x : ℂ) + (r : ℂ) * I) z)
      (Metric.sphere (0 : ℂ) ρ) := continuousOn_intervalIntegral hS hrr c2
  have s3 : ContinuousOn (fun z => I * ∫ y in (-r)..r, K ((r : ℂ) + (y : ℂ) * I) z)
      (Metric.sphere (0 : ℂ) ρ) := continuousOn_const.mul (continuousOn_intervalIntegral hS hrr c3)
  have s4 : ContinuousOn (fun z => I * ∫ y in (-r)..r, K (((-r : ℝ) : ℂ) + (y : ℂ) * I) z)
      (Metric.sphere (0 : ℂ) ρ) := continuousOn_const.mul (continuousOn_intervalIntegral hS hrr c4)
  have s12 : ContinuousOn (fun z => (∫ x in (-r)..r, K ((x : ℂ) + ((-r : ℝ) : ℂ) * I) z)
      - ∫ x in (-r)..r, K ((x : ℂ) + (r : ℂ) * I) z) (Metric.sphere (0 : ℂ) ρ) := s1.sub s2
  have s123 : ContinuousOn (fun z => (∫ x in (-r)..r, K ((x : ℂ) + ((-r : ℝ) : ℂ) * I) z)
      - (∫ x in (-r)..r, K ((x : ℂ) + (r : ℂ) * I) z)
      + I * ∫ y in (-r)..r, K ((r : ℂ) + (y : ℂ) * I) z) (Metric.sphere (0 : ℂ) ρ) := s12.add s3
  unfold sqInt
  rw [cc_sub hρ n s123 s4, cc_add hρ n s12 s3, cc_sub hρ n s1 s2, cc_const_mul, cc_const_mul,
    cc_intervalIntegral hρ n hrr c1, cc_intervalIntegral hρ n hrr c2,
    cc_intervalIntegral hρ n hrr c3, cc_intervalIntegral hρ n hrr c4]

theorem cc_cc_sqInt {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 ≤ r) (m n : ℕ) {G : ℂ → ℂ → ℂ → ℂ}
    (hG : ContinuousOn (fun x : ℂ × ℂ × ℂ => G x.1 x.2.1 x.2.2)
      (sqBdy r ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ)) :
    ContinuousOn (fun ε => cc ρ m (fun a => cc ρ n (fun b => G ε a b))) (sqBdy r) ∧
    cc ρ m (fun a => cc ρ n (fun b => sqInt r (fun ε => G ε a b)))
      = sqInt r (fun ε => cc ρ m (fun a => cc ρ n (fun b => G ε a b))) := by
  have h1 : ContinuousOn (fun x : ℂ × ℂ => cc ρ n (fun b => G x.1 x.2 b))
      (sqBdy r ×ˢ Metric.sphere (0 : ℂ) ρ) := by
    apply continuousOn_cc hρ n (f := fun (x : ℂ × ℂ) b => G x.1 x.2 b)
    exact hG.comp (by fun_prop : Continuous fun x : (ℂ × ℂ) × ℂ => (x.1.1, x.1.2, x.2)).continuousOn
      (fun x hx => ⟨hx.1.1, hx.1.2, hx.2⟩)
  refine ⟨continuousOn_cc hρ m (f := fun ε a => cc ρ n (fun b => G ε a b)) h1, ?_⟩
  have e : cc ρ m (fun a => cc ρ n (fun b => sqInt r (fun ε => G ε a b)))
      = cc ρ m (fun a => sqInt r (fun ε => cc ρ n (fun b => G ε a b))) := by
    apply cc_congr hρ.le
    intro a ha
    apply cc_sqInt hρ hr n (K := fun ε b => G ε a b)
    exact hG.comp (by fun_prop : Continuous fun x : ℂ × ℂ => (x.1, a, x.2)).continuousOn
      (fun x hx => ⟨hx.1, by simpa using ha, hx.2⟩)
  rw [e]
  exact cc_sqInt hρ hr m (K := fun ε a => cc ρ n (fun b => G ε a b)) h1

theorem cc_cc_cc_sqInt {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 ≤ r) (l m n : ℕ) {G : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hG : ContinuousOn (fun x : ℂ × ℂ × ℂ × ℂ => G x.1 x.2.1 x.2.2.1 x.2.2.2)
      (sqBdy r ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ)) :
    ContinuousOn (fun ε => cc ρ l (fun a => cc ρ m (fun b => cc ρ n (fun c => G ε a b c))))
      (sqBdy r) ∧
    cc ρ l (fun a => cc ρ m (fun b => cc ρ n (fun c => sqInt r (fun ε => G ε a b c))))
      = sqInt r (fun ε => cc ρ l (fun a => cc ρ m (fun b => cc ρ n (fun c => G ε a b c)))) := by
  have h1 : ContinuousOn (fun x : ℂ × ℂ × ℂ => cc ρ n (fun c => G x.1 x.2.1 x.2.2 c))
      (sqBdy r ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ) := by
    apply continuousOn_cc hρ n (f := fun (x : ℂ × ℂ × ℂ) c => G x.1 x.2.1 x.2.2 c)
    exact hG.comp
      (by fun_prop : Continuous fun x : (ℂ × ℂ × ℂ) × ℂ => (x.1.1, x.1.2.1, x.1.2.2, x.2)).continuousOn
      (fun x hx => ⟨hx.1.1, hx.1.2.1, hx.1.2.2, hx.2⟩)
  obtain ⟨h2, h3⟩ := cc_cc_sqInt hρ hr l m (G := fun ε a b => cc ρ n (fun c => G ε a b c)) h1
  refine ⟨h2, ?_⟩
  have e : cc ρ l (fun a => cc ρ m (fun b => cc ρ n (fun c => sqInt r (fun ε => G ε a b c))))
      = cc ρ l (fun a => cc ρ m (fun b => sqInt r (fun ε => cc ρ n (fun c => G ε a b c)))) := by
    apply cc_congr hρ.le
    intro a ha
    apply cc_congr hρ.le
    intro b hb
    apply cc_sqInt hρ hr n (K := fun ε c => G ε a b c)
    exact hG.comp (by fun_prop : Continuous fun x : ℂ × ℂ => (x.1, a, b, x.2)).continuousOn
      (fun x hx => ⟨hx.1, by simpa using ha, by simpa using hb, hx.2⟩)
  rw [e]
  exact h3

end SQ

theorem polyCont_sqInt {ρ r : ℝ} (hr : 0 ≤ r) {K : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ}
    (hK : ContinuousOn (fun x : ℂ × ℂ × ℂ × ℂ × ℂ => K x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (sqBdy r ×ˢ polyD ρ)) :
    PolyCont ρ (fun α ν β w => sqInt r (fun ε => K ε α ν β w)) := by
  have hrr : -r ≤ r := by linarith
  have hc := SQ.isCompact_polyD ρ
  have c1 : ContinuousOn (fun p : ℝ × (ℂ × ℂ × ℂ × ℂ) =>
      K ((p.1 : ℂ) + ((-r : ℝ) : ℂ) * I) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (Set.Icc (-r) r ×ˢ polyD ρ) :=
    hK.comp (by fun_prop : Continuous fun p : ℝ × (ℂ × ℂ × ℂ × ℂ) =>
        ((p.1 : ℂ) + ((-r : ℝ) : ℂ) * I, p.2)).continuousOn
      (fun p hp => ⟨bottom_mem_sqBdy (abs_le.mpr hp.1), hp.2⟩)
  have c2 : ContinuousOn (fun p : ℝ × (ℂ × ℂ × ℂ × ℂ) =>
      K ((p.1 : ℂ) + (r : ℂ) * I) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (Set.Icc (-r) r ×ˢ polyD ρ) :=
    hK.comp (by fun_prop : Continuous fun p : ℝ × (ℂ × ℂ × ℂ × ℂ) =>
        ((p.1 : ℂ) + (r : ℂ) * I, p.2)).continuousOn
      (fun p hp => ⟨top_mem_sqBdy (abs_le.mpr hp.1), hp.2⟩)
  have c3 : ContinuousOn (fun p : ℝ × (ℂ × ℂ × ℂ × ℂ) =>
      K ((r : ℂ) + (p.1 : ℂ) * I) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (Set.Icc (-r) r ×ˢ polyD ρ) :=
    hK.comp (by fun_prop : Continuous fun p : ℝ × (ℂ × ℂ × ℂ × ℂ) =>
        ((r : ℂ) + (p.1 : ℂ) * I, p.2)).continuousOn
      (fun p hp => ⟨right_mem_sqBdy (abs_le.mpr hp.1), hp.2⟩)
  have c4 : ContinuousOn (fun p : ℝ × (ℂ × ℂ × ℂ × ℂ) =>
      K (((-r : ℝ) : ℂ) + (p.1 : ℂ) * I) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (Set.Icc (-r) r ×ˢ polyD ρ) :=
    hK.comp (by fun_prop : Continuous fun p : ℝ × (ℂ × ℂ × ℂ × ℂ) =>
        (((-r : ℝ) : ℂ) + (p.1 : ℂ) * I, p.2)).continuousOn
      (fun p hp => ⟨left_mem_sqBdy (abs_le.mpr hp.1), hp.2⟩)
  have s1 := SQ.continuousOn_intervalIntegral hc hrr (G := fun (t : ℝ) (x : ℂ × ℂ × ℂ × ℂ) =>
    K ((t : ℂ) + ((-r : ℝ) : ℂ) * I) x.1 x.2.1 x.2.2.1 x.2.2.2) c1
  have s2 := SQ.continuousOn_intervalIntegral hc hrr (G := fun (t : ℝ) (x : ℂ × ℂ × ℂ × ℂ) =>
    K ((t : ℂ) + (r : ℂ) * I) x.1 x.2.1 x.2.2.1 x.2.2.2) c2
  have s3 := SQ.continuousOn_intervalIntegral hc hrr (G := fun (t : ℝ) (x : ℂ × ℂ × ℂ × ℂ) =>
    K ((r : ℂ) + (t : ℂ) * I) x.1 x.2.1 x.2.2.1 x.2.2.2) c3
  have s4 := SQ.continuousOn_intervalIntegral hc hrr (G := fun (t : ℝ) (x : ℂ × ℂ × ℂ × ℂ) =>
    K (((-r : ℝ) : ℂ) + (t : ℂ) * I) x.1 x.2.1 x.2.2.1 x.2.2.2) c4
  unfold PolyCont sqInt
  exact ((s1.sub s2).add (continuousOn_const.mul s3)).sub (continuousOn_const.mul s4)

theorem DDc_sqInt {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 ≤ r) {K : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ}
    (hK : ContinuousOn (fun x : ℂ × ℂ × ℂ × ℂ × ℂ => K x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (sqBdy r ×ˢ polyD ρ)) :
    DDc ρ (fun α ν β w => sqInt r (fun ε => K ε α ν β w)) = sqInt r (fun ε => DDc ρ (K ε)) := by
  have h0 : ‖(0 : ℂ)‖ ≤ ρ := by simpa using hρ.le
  have hS : ∀ {z : ℂ}, z ∈ Metric.sphere (0 : ℂ) ρ → ‖z‖ ≤ ρ := fun hz =>
    (mem_sphere_zero_iff_norm.mp hz).le
  have g1 : ContinuousOn (fun x : ℂ × ℂ × ℂ => K x.1 x.2.1 0 x.2.2 0)
      (sqBdy r ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ) :=
    hK.comp (by fun_prop : Continuous fun x : ℂ × ℂ × ℂ =>
        (x.1, x.2.1, (0 : ℂ), x.2.2, (0 : ℂ))).continuousOn
      (fun x hx => ⟨hx.1, hS hx.2.1, h0, hS hx.2.2, h0⟩)
  have g2 : ContinuousOn (fun x : ℂ × ℂ × ℂ × ℂ => K x.1 x.2.1 x.2.2.1 x.2.2.2 0)
      (sqBdy r ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ) :=
    hK.comp (by fun_prop : Continuous fun x : ℂ × ℂ × ℂ × ℂ =>
        (x.1, x.2.1, x.2.2.1, x.2.2.2, (0 : ℂ))).continuousOn
      (fun x hx => ⟨hx.1, hS hx.2.1, hS hx.2.2.1, hS hx.2.2.2, h0⟩)
  have g3 : ContinuousOn (fun x : ℂ × ℂ × ℂ × ℂ => K x.1 x.2.1 0 x.2.2.2 x.2.2.1)
      (sqBdy r ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ ×ˢ Metric.sphere (0 : ℂ) ρ) :=
    hK.comp (by fun_prop : Continuous fun x : ℂ × ℂ × ℂ × ℂ =>
        (x.1, x.2.1, (0 : ℂ), x.2.2.2, x.2.2.1)).continuousOn
      (fun x hx => ⟨hx.1, hS hx.2.1, h0, hS hx.2.2.2, hS hx.2.2.1⟩)
  obtain ⟨a1, b1⟩ := SQ.cc_cc_sqInt hρ hr 2 1 (G := fun ε a b => K ε a 0 b 0) g1
  obtain ⟨a2, b2⟩ := SQ.cc_cc_cc_sqInt hρ hr 1 1 1 (G := fun ε a b c => K ε a b c 0) g2
  obtain ⟨a3, b3⟩ := SQ.cc_cc_cc_sqInt hρ hr 1 1 1 (G := fun ε a b c => K ε a 0 c b) g3
  have a1' : ContinuousOn (fun ε => 2 * cc ρ 2 (fun α => cc ρ 1 (fun β => K ε α 0 β 0)))
      (sqBdy r) := continuousOn_const.mul a1
  have a12 : ContinuousOn (fun ε => 2 * cc ρ 2 (fun α => cc ρ 1 (fun β => K ε α 0 β 0))
      + cc ρ 1 (fun α => cc ρ 1 (fun ν => cc ρ 1 (fun β => K ε α ν β 0)))) (sqBdy r) := a1'.add a2
  have e : (fun ε => DDc ρ (K ε)) = fun ε => (-1 : ℂ) *
      (2 * cc ρ 2 (fun α => cc ρ 1 (fun β => K ε α 0 β 0))
        + cc ρ 1 (fun α => cc ρ 1 (fun ν => cc ρ 1 (fun β => K ε α ν β 0)))
        + cc ρ 1 (fun α => cc ρ 1 (fun w => cc ρ 1 (fun β => K ε α 0 β w)))) := by
    funext ε
    unfold DDc
    ring
  rw [e, sqInt_const_mul, sqInt_add hr a12 a3, sqInt_add hr a1' a2, sqInt_const_mul]
  unfold DDc
  rw [b1, b2, b3]
  ring

end BHB.MTP
end
end Src_BHB_MainTP_Square

section Src_BHB_MainTP_Contour

open MeasureTheory Complex
open scoped BigOperators Nat Real

noncomputable section

namespace BHB.MTP

namespace TC

open Filter Topology

theorem rpow_neg_two {x : ℝ} (hx : 0 ≤ x) : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
  rw [Real.rpow_neg hx, Real.rpow_two]

theorem integral_one_add_abs_rpow_neg_two : ∫ t : ℝ, (1 + |t|) ^ (-2 : ℝ) = 2 := by
  rw [integral_comp_abs (f := fun x : ℝ => (1 + x) ^ (-2 : ℝ))]
  have h1 : ∫ x in Set.Ioi (0 : ℝ), (1 + x) ^ (-2 : ℝ) = ∫ x in Set.Ioi (1 : ℝ), x ^ (-2 : ℝ) := by
    have h := (measurePreserving_add_right (volume : Measure ℝ) 1).setIntegral_preimage_emb
      (measurableEmbedding_addRight 1) (fun x : ℝ => x ^ (-2 : ℝ)) (Set.Ioi 1)
    simp only [Set.preimage_add_const_Ioi, sub_self] at h
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    simp only [add_comm]
  rw [h1, integral_Ioi_rpow_of_lt (by norm_num) one_pos]
  norm_num

theorem integrable_decay (K : ℝ) : Integrable (fun t : ℝ => K * (1 + |t|) ^ (-2 : ℝ)) := by
  have h : Integrable (fun t : ℝ => K * (1 + ‖t‖) ^ (-(2 : ℝ))) :=
    (integrable_one_add_norm (by simp)).const_mul K
  simpa only [Real.norm_eq_abs] using h

theorem integrableOn_of_decay {g : ℝ → ℂ} {s : Set ℝ} (hs : MeasurableSet s)
    (hg : ContinuousOn g s) {K : ℝ} (hK : ∀ t ∈ s, ‖g t‖ ≤ K * (1 + |t|) ^ (-2 : ℝ)) :
    IntegrableOn g s := by
  refine Integrable.mono' (integrable_decay K).integrableOn (hg.aestronglyMeasurable hs) ?_
  exact (ae_restrict_iff' hs).mpr (Eventually.of_forall hK)

theorem tendsto_decay_atTop (B r : ℝ) :
    Tendsto (fun U : ℝ => B * (1 + |U|) ^ (-2 : ℝ) * |r - -r|) atTop (𝓝 0) := by
  have h1 : Tendsto (fun U : ℝ => 1 + |U|) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_abs_atTop_atTop
  have h2 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp h1
  have h3 := (h2.const_mul B).mul_const |r - -r|
  simpa using h3

theorem middle_strip_zero {Ψ : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hdiff : ∀ s : ℂ, -r ≤ s.re → s.re ≤ r → r ≤ |s.im| → DifferentiableAt ℂ Ψ s)
    (hcont : ContinuousOn Ψ (sqBdy r))
    {B : ℝ} (hB : ∀ s : ℂ, -r ≤ s.re → s.re ≤ r → r ≤ |s.im| →
      ‖Ψ s‖ ≤ B * (1 + |s.im|) ^ (-2 : ℝ)) :
    (∫ t : ℝ, Ψ ((r : ℂ) + t * I)) - ∫ t : ℝ, Ψ (((-r : ℝ) : ℂ) + t * I) = -I * sqInt r Ψ := by
  have hr0 : (0 : ℝ) ≤ r := hr.le
  have hrr : -r ≤ r := by linarith

  have hline : ∀ σ : ℝ, -r ≤ σ → σ ≤ r →
      IntegrableOn (fun t : ℝ => Ψ ((σ : ℂ) + t * I)) (Set.Ioi r) ∧
      IntegrableOn (fun t : ℝ => Ψ ((σ : ℂ) + t * I)) (Set.Iic (-r)) := by
    intro σ h1 h2
    have hc : ∀ t : ℝ, r ≤ |t| → ContinuousAt (fun t : ℝ => Ψ ((σ : ℂ) + t * I)) t := by
      intro t ht
      have hd := hdiff ((σ : ℂ) + t * I) (by simpa using h1) (by simpa using h2) (by simpa using ht)
      have hc1 : ContinuousAt (fun t : ℝ => (σ : ℂ) + (t : ℂ) * I) t := by fun_prop
      exact ContinuousAt.comp (f := fun t : ℝ => (σ : ℂ) + (t : ℂ) * I) hd.continuousAt hc1
    have hb : ∀ t : ℝ, r ≤ |t| → ‖Ψ ((σ : ℂ) + t * I)‖ ≤ B * (1 + |t|) ^ (-2 : ℝ) := by
      intro t ht
      have := hB ((σ : ℂ) + t * I) (by simpa using h1) (by simpa using h2) (by simpa using ht)
      simpa using this
    constructor
    · refine integrableOn_of_decay measurableSet_Ioi
        (fun t ht => (hc t ?_).continuousWithinAt) (fun t ht => hb t ?_)
      · exact (le_of_lt ht).trans (le_abs_self t)
      · exact (le_of_lt ht).trans (le_abs_self t)
    · refine integrableOn_of_decay measurableSet_Iic
        (fun t ht => (hc t ?_).continuousWithinAt) (fun t ht => hb t ?_)
      · have : t ≤ -r := ht
        exact (by linarith : r ≤ -t).trans (neg_le_abs t)
      · have : t ≤ -r := ht
        exact (by linarith : r ≤ -t).trans (neg_le_abs t)
  obtain ⟨hRp, hRm⟩ := hline r hrr le_rfl
  obtain ⟨hLp, hLm⟩ := hline (-r) le_rfl hrr
  have hRmid : IntervalIntegrable (fun t : ℝ => Ψ ((r : ℂ) + t * I)) volume (-r) r := by
    apply ContinuousOn.intervalIntegrable
    refine hcont.comp (by fun_prop) (fun t ht => ?_)
    exact right_mem_sqBdy (abs_le_of_mem_uIcc hr0 ht)
  have hLmid : IntervalIntegrable (fun t : ℝ => Ψ (((-r : ℝ) : ℂ) + t * I)) volume (-r) r := by
    apply ContinuousOn.intervalIntegrable
    refine hcont.comp (by fun_prop) (fun t ht => ?_)
    exact left_mem_sqBdy (abs_le_of_mem_uIcc hr0 ht)

  have hbound : ∀ U : ℝ, r ≤ |U| →
      ‖∫ x : ℝ in (-r)..r, Ψ ((x : ℂ) + ((U : ℝ) : ℂ) * I)‖
        ≤ B * (1 + |U|) ^ (-2 : ℝ) * |r - -r| := by
    intro U hU
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le hrr] at hx
    have := hB ((x : ℂ) + ((U : ℝ) : ℂ) * I) (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using hU)
    simpa using this
  have hH2 : Tendsto (fun U : ℝ => ∫ x : ℝ in (-r)..r, Ψ ((x : ℂ) + ((U : ℝ) : ℂ) * I))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_decay_atTop B r)
    filter_upwards [eventually_ge_atTop r] with U hU using hbound U (hU.trans (le_abs_self U))
  have hH1 : Tendsto (fun U : ℝ => ∫ x : ℝ in (-r)..r, Ψ ((x : ℂ) + ((-U : ℝ) : ℂ) * I))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_decay_atTop B r)
    filter_upwards [eventually_ge_atTop r] with U hU
    have := hbound (-U) (by rw [abs_neg]; exact hU.trans (le_abs_self U))
    simpa using this

  have hup : ∀ U : ℝ, r ≤ U →
      (∫ x : ℝ in (-r)..r, Ψ ((x : ℂ) + (r : ℂ) * I))
        - (∫ x : ℝ in (-r)..r, Ψ ((x : ℂ) + ((U : ℝ) : ℂ) * I))
        + I • (∫ y : ℝ in r..U, Ψ ((r : ℂ) + y * I))
        - I • (∫ y : ℝ in r..U, Ψ (((-r : ℝ) : ℂ) + y * I)) = 0 := by
    intro U hU
    have := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable Ψ
      (⟨-r, r⟩ : ℂ) (⟨r, U⟩ : ℂ) ∅ Set.countable_empty ?_ ?_
    · simpa using this
    · intro s hs
      rw [Complex.mem_reProdIm] at hs
      obtain ⟨h1, h2⟩ := hs
      simp only [Set.uIcc_of_le hrr, Set.uIcc_of_le hU, Set.mem_Icc] at h1 h2
      exact (hdiff s h1.1 h1.2 (h2.1.trans (le_abs_self _))).continuousAt.continuousWithinAt
    · intro s hs
      have h0 := hs.1
      rw [Complex.mem_reProdIm] at h0
      obtain ⟨h1, h2⟩ := h0
      simp only [min_eq_left hrr, max_eq_right hrr, min_eq_left hU, max_eq_right hU,
        Set.mem_Ioo] at h1 h2
      exact hdiff s h1.1.le h1.2.le (h2.1.le.trans (le_abs_self _))

  have hlow : ∀ U : ℝ, r ≤ U →
      (∫ x : ℝ in (-r)..r, Ψ ((x : ℂ) + ((-U : ℝ) : ℂ) * I))
        - (∫ x : ℝ in (-r)..r, Ψ ((x : ℂ) + ((-r : ℝ) : ℂ) * I))
        + I • (∫ y : ℝ in (-U)..(-r), Ψ ((r : ℂ) + y * I))
        - I • (∫ y : ℝ in (-U)..(-r), Ψ (((-r : ℝ) : ℂ) + y * I)) = 0 := by
    intro U hU
    have hU' : -U ≤ -r := by linarith
    have := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable Ψ
      (⟨-r, -U⟩ : ℂ) (⟨r, -r⟩ : ℂ) ∅ Set.countable_empty ?_ ?_
    · simpa using this
    · intro s hs
      rw [Complex.mem_reProdIm] at hs
      obtain ⟨h1, h2⟩ := hs
      simp only [Set.uIcc_of_le hrr, Set.uIcc_of_le hU', Set.mem_Icc] at h1 h2
      exact (hdiff s h1.1 h1.2
        ((by linarith [h2.2] : r ≤ -s.im).trans (neg_le_abs _))).continuousAt.continuousWithinAt
    · intro s hs
      have h0 := hs.1
      rw [Complex.mem_reProdIm] at h0
      obtain ⟨h1, h2⟩ := h0
      simp only [min_eq_left hrr, max_eq_right hrr, min_eq_left hU', max_eq_right hU',
        Set.mem_Ioo] at h1 h2
      exact hdiff s h1.1.le h1.2.le ((by linarith [h2.2] : r ≤ -s.im).trans (neg_le_abs _))

  have hVRp := intervalIntegral_tendsto_integral_Ioi r hRp tendsto_id
  have hVLp := intervalIntegral_tendsto_integral_Ioi r hLp tendsto_id
  have hVRm := intervalIntegral_tendsto_integral_Iic (-r) hRm tendsto_neg_atTop_atBot
  have hVLm := intervalIntegral_tendsto_integral_Iic (-r) hLm tendsto_neg_atTop_atBot

  have E1 : (∫ x : ℝ in (-r)..r, Ψ ((x : ℂ) + (r : ℂ) * I)) - 0
      + I • (∫ y in Set.Ioi r, Ψ ((r : ℂ) + y * I))
      - I • (∫ y in Set.Ioi r, Ψ (((-r : ℝ) : ℂ) + y * I)) = 0 := by
    have hlim := ((tendsto_const_nhds (x := ∫ x : ℝ in (-r)..r, Ψ ((x : ℂ) + (r : ℂ) * I))
      (f := (atTop : Filter ℝ))).sub hH2).add (hVRp.const_smul I) |>.sub (hVLp.const_smul I)
    have hzero : Tendsto (fun U : ℝ =>
        (∫ x : ℝ in (-r)..r, Ψ ((x : ℂ) + (r : ℂ) * I))
          - (∫ x : ℝ in (-r)..r, Ψ ((x : ℂ) + ((U : ℝ) : ℂ) * I))
          + I • (∫ y : ℝ in r..U, Ψ ((r : ℂ) + y * I))
          - I • (∫ y : ℝ in r..U, Ψ (((-r : ℝ) : ℂ) + y * I))) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop r] with U hU using (hup U hU).symm
    exact tendsto_nhds_unique hlim hzero
  have E2 : 0 - (∫ x : ℝ in (-r)..r, Ψ ((x : ℂ) + ((-r : ℝ) : ℂ) * I))
      + I • (∫ y in Set.Iic (-r), Ψ ((r : ℂ) + y * I))
      - I • (∫ y in Set.Iic (-r), Ψ (((-r : ℝ) : ℂ) + y * I)) = 0 := by
    have hlim := (hH1.sub (tendsto_const_nhds
      (x := ∫ x : ℝ in (-r)..r, Ψ ((x : ℂ) + ((-r : ℝ) : ℂ) * I))
      (f := (atTop : Filter ℝ)))).add (hVRm.const_smul I) |>.sub (hVLm.const_smul I)
    have hzero : Tendsto (fun U : ℝ =>
        (∫ x : ℝ in (-r)..r, Ψ ((x : ℂ) + ((-U : ℝ) : ℂ) * I))
          - (∫ x : ℝ in (-r)..r, Ψ ((x : ℂ) + ((-r : ℝ) : ℂ) * I))
          + I • (∫ y : ℝ in (-U)..(-r), Ψ ((r : ℂ) + y * I))
          - I • (∫ y : ℝ in (-U)..(-r), Ψ (((-r : ℝ) : ℂ) + y * I))) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop r] with U hU using (hlow U hU).symm
    exact tendsto_nhds_unique hlim hzero

  have hRsplit : ∫ t : ℝ, Ψ ((r : ℂ) + t * I)
      = (∫ y in Set.Iic (-r), Ψ ((r : ℂ) + y * I)) + (∫ y in (-r)..r, Ψ ((r : ℂ) + y * I))
        + ∫ y in Set.Ioi r, Ψ ((r : ℂ) + y * I) := by
    have hI : IntegrableOn (fun t : ℝ => Ψ ((r : ℂ) + t * I)) (Set.Ioi (-r)) := by
      have := hRmid.1.union hRp
      rwa [Set.Ioc_union_Ioi_eq_Ioi hrr] at this
    rw [← intervalIntegral.integral_Iic_add_Ioi hRm hI,
      ← intervalIntegral.integral_interval_add_Ioi hI hRp]
    ring
  have hLsplit : ∫ t : ℝ, Ψ (((-r : ℝ) : ℂ) + t * I)
      = (∫ y in Set.Iic (-r), Ψ (((-r : ℝ) : ℂ) + y * I))
        + (∫ y in (-r)..r, Ψ (((-r : ℝ) : ℂ) + y * I))
        + ∫ y in Set.Ioi r, Ψ (((-r : ℝ) : ℂ) + y * I) := by
    have hI : IntegrableOn (fun t : ℝ => Ψ (((-r : ℝ) : ℂ) + t * I)) (Set.Ioi (-r)) := by
      have := hLmid.1.union hLp
      rwa [Set.Ioc_union_Ioi_eq_Ioi hrr] at this
    rw [← intervalIntegral.integral_Iic_add_Ioi hLm hI,
      ← intervalIntegral.integral_interval_add_Ioi hI hLp]
    ring
  rw [hRsplit, hLsplit]
  unfold sqInt
  simp only [smul_eq_mul] at E1 E2
  linear_combination (-I) * E1 + (-I) * E2
    + ((∫ y in Set.Ioi r, Ψ ((r : ℂ) + y * I)) - (∫ y in Set.Ioi r, Ψ (((-r : ℝ) : ℂ) + y * I))
      + (∫ y in Set.Iic (-r), Ψ ((r : ℂ) + y * I))
      - (∫ y in Set.Iic (-r), Ψ (((-r : ℝ) : ℂ) + y * I))
      + (∫ y in (-r)..r, Ψ ((r : ℂ) + y * I))
      - (∫ y in (-r)..r, Ψ (((-r : ℝ) : ℂ) + y * I))) * Complex.I_mul_I

end TC

theorem exists_strip_bound {Φ : ℂ → ℂ} {σ₀ c r₀ : ℝ}
    (hcont : ContinuousOn Φ {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ c ∧ ¬ (|s.re - 1| < r₀ ∧ |s.im| < r₀)})
    {B : ℝ} (hB : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → 1 ≤ |s.im| →
      ‖Φ s‖ ≤ B * (1 + |s.im|) ^ (-2 : ℝ)) :
    ∃ B' : ℝ, ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → ¬ (|s.re - 1| < r₀ ∧ |s.im| < r₀) →
      ‖Φ s‖ ≤ B' * (1 + |s.im|) ^ (-2 : ℝ) := by

  have hclosed : IsClosed {s : ℂ | ¬ (|s.re - 1| < r₀ ∧ |s.im| < r₀)} := by
    have e : {s : ℂ | ¬ (|s.re - 1| < r₀ ∧ |s.im| < r₀)}
        = ({s : ℂ | |s.re - 1| < r₀} ∩ {s : ℂ | |s.im| < r₀})ᶜ := by
      ext s
      simp
    rw [e]
    apply IsOpen.isClosed_compl
    exact (isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_lt (by fun_prop) continuous_const)
  have hK : IsCompact ((Set.Icc σ₀ c ×ℂ Set.Icc (-1 : ℝ) 1)
      ∩ {s : ℂ | ¬ (|s.re - 1| < r₀ ∧ |s.im| < r₀)}) :=
    (isCompact_Icc.reProdIm isCompact_Icc).inter_right hclosed
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := Φ) (hcont.mono (by
    intro s hs
    have h1 := hs.1
    rw [Complex.mem_reProdIm] at h1
    exact ⟨h1.1.1, h1.1.2, hs.2⟩))
  refine ⟨max B (4 * M), ?_⟩
  intro s h1 h2 h3
  have hpos : (0 : ℝ) < (1 + |s.im|) ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  by_cases him : 1 ≤ |s.im|
  · exact (hB s h1 h2 him).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le)
  · have him' : |s.im| ≤ 1 := (not_le.mp him).le
    have hsK : s ∈ (Set.Icc σ₀ c ×ℂ Set.Icc (-1 : ℝ) 1)
        ∩ {s : ℂ | ¬ (|s.re - 1| < r₀ ∧ |s.im| < r₀)} := by
      refine ⟨?_, h3⟩
      rw [Complex.mem_reProdIm]
      exact ⟨⟨h1, h2⟩, abs_le.mp him'⟩
    have hΦ := hM s hsK
    have hM0 : 0 ≤ M := (norm_nonneg _).trans hΦ
    have hquarter : (1 / 4 : ℝ) ≤ (1 + |s.im|) ^ (-2 : ℝ) := by
      rw [TC.rpow_neg_two (by positivity)]
      rw [one_div, inv_le_inv₀ (by norm_num) (by positivity)]
      have : 0 ≤ |s.im| := abs_nonneg _
      nlinarith
    calc ‖Φ s‖ ≤ M := hΦ
      _ = 4 * M * (1 / 4) := by ring
      _ ≤ 4 * M * (1 + |s.im|) ^ (-2 : ℝ) :=
          mul_le_mul_of_nonneg_left hquarter (by positivity)
      _ ≤ max B (4 * M) * (1 + |s.im|) ^ (-2 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le

theorem norm_integral_le_of_decay {f : ℝ → ℂ} {K : ℝ}
    (h : ∀ t : ℝ, ‖f t‖ ≤ K * (1 + |t|) ^ (-2 : ℝ)) : ‖∫ t : ℝ, f t‖ ≤ 2 * K := by
  calc ‖∫ t : ℝ, f t‖ ≤ ∫ t : ℝ, K * (1 + |t|) ^ (-2 : ℝ) :=
        norm_integral_le_of_norm_le (TC.integrable_decay K) (Filter.Eventually.of_forall h)
    _ = 2 * K := by
        rw [integral_const_mul, TC.integral_one_add_abs_rpow_neg_two]
        ring

theorem middle_strip_eq_sqInt {Φ : ℂ → ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hdiff : ∀ s : ℂ, 1 - r₀ ≤ s.re → s.re ≤ 1 + r₀ → r₀ ≤ |s.im| → DifferentiableAt ℂ Φ s)
    (hcont : ContinuousOn Φ {s : ℂ | max |s.re - 1| |s.im| = r₀})
    {B : ℝ} (hB : ∀ s : ℂ, 1 - r₀ ≤ s.re → s.re ≤ 1 + r₀ → r₀ ≤ |s.im| →
      ‖Φ s‖ ≤ B * (1 + |s.im|) ^ (-2 : ℝ)) :
    (∫ t : ℝ, Φ (((1 + r₀ : ℝ) : ℂ) + t * I)) - ∫ t : ℝ, Φ (((1 - r₀ : ℝ) : ℂ) + t * I)
      = -I * sqInt r₀ (fun ε => Φ (1 + ε)) := by
  have key := TC.middle_strip_zero (Ψ := fun ε => Φ (1 + ε)) hr₀ ?_ ?_ (B := B) ?_
  · rw [← key]
    congr 1
    · refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      show Φ (((1 + r₀ : ℝ) : ℂ) + t * I) = Φ (1 + ((r₀ : ℂ) + t * I))
      congr 1
      push_cast
      ring
    · refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      show Φ (((1 - r₀ : ℝ) : ℂ) + t * I) = Φ (1 + (((-r₀ : ℝ) : ℂ) + t * I))
      congr 1
      push_cast
      ring
  · intro s h1 h2 h3
    have hd := hdiff (1 + s) (by simp; linarith) (by simp; linarith) (by simpa using h3)
    have hd1 : DifferentiableAt ℂ (fun ε : ℂ => 1 + ε) s := by fun_prop
    exact DifferentiableAt.comp (f := fun ε : ℂ => 1 + ε) s hd hd1
  · refine hcont.comp (by fun_prop) (fun ε hε => ?_)
    have h' : max |ε.re| |ε.im| = r₀ := hε
    show max |(1 + ε).re - 1| |(1 + ε).im| = r₀
    simpa using h'
  · intro s h1 h2 h3
    have := hB (1 + s) (by simp; linarith) (by simp; linarith) (by simpa using h3)
    simpa using this

theorem vertical_sub_vertical_eq_sqInt {Φ : ℂ → ℂ} {σ₀ c r₀ : ℝ} (hr₀ : 0 < r₀)
    (h1 : σ₀ < 1 - r₀) (h2 : 1 + r₀ < c) {S : Set ℂ}
    (hS : ∀ s ∈ S, |s.re - 1| < r₀ ∧ |s.im| < r₀)
    (hdiff : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → s ∉ S → DifferentiableAt ℂ Φ s)
    {B : ℝ} (hB : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → 1 ≤ |s.im| →
      ‖Φ s‖ ≤ B * (1 + |s.im|) ^ (-2 : ℝ)) :
    Integrable (fun t : ℝ => Φ ((c : ℂ) + t * I)) ∧
    Integrable (fun t : ℝ => Φ ((σ₀ : ℂ) + t * I)) ∧
    (∫ t : ℝ, Φ ((c : ℂ) + t * I)) - ∫ t : ℝ, Φ ((σ₀ : ℂ) + t * I)
      = -I * sqInt r₀ (fun ε => Φ (1 + ε)) := by
  have hnotS : ∀ s : ℂ, ¬ (|s.re - 1| < r₀ ∧ |s.im| < r₀) → s ∉ S := fun s hs h => hs (hS s h)
  have hcont : ContinuousOn Φ
      {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ c ∧ ¬ (|s.re - 1| < r₀ ∧ |s.im| < r₀)} :=
    fun s hs => (hdiff s hs.1 hs.2.1 (hnotS s hs.2.2)).continuousAt.continuousWithinAt
  obtain ⟨B', hB'⟩ := exists_strip_bound hcont hB

  have houtR : ∀ s : ℂ, 1 + r₀ ≤ s.re → ¬ (|s.re - 1| < r₀ ∧ |s.im| < r₀) := by
    intro s hs h
    have := (abs_lt.mp h.1).2
    linarith
  have houtL : ∀ s : ℂ, s.re ≤ 1 - r₀ → ¬ (|s.re - 1| < r₀ ∧ |s.im| < r₀) := by
    intro s hs h
    have := (abs_lt.mp h.1).1
    linarith

  have hcontR : ContinuousOn Φ {s : ℂ | 1 + r₀ ≤ s.re ∧ s.re ≤ c} := fun s hs =>
    (hdiff s (by linarith [hs.1]) hs.2 (hnotS s (houtR s hs.1))).continuousAt.continuousWithinAt
  have hBR : ∀ s : ℂ, 1 + r₀ ≤ s.re → s.re ≤ c → ‖Φ s‖ ≤ B' * (1 + |s.im|) ^ (-(2 : ℝ)) :=
    fun s hs1 hs2 => hB' s (by linarith) hs2 (houtR s hs1)
  have hR : ∫ t : ℝ, Φ ((c : ℂ) + t * I) = ∫ t : ℝ, Φ (((1 + r₀ : ℝ) : ℂ) + t * I) :=
    BHB.vertical_integral_shift h2.le Set.countable_empty hcontR
      (fun s hs1 hs2 _ => hdiff s (by linarith) hs2.le (hnotS s (houtR s hs1.le)))
      (by norm_num : (1 : ℝ) < 2) hBR

  have hcontL : ContinuousOn Φ {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ 1 - r₀} := fun s hs =>
    (hdiff s hs.1 (by linarith [hs.2]) (hnotS s (houtL s hs.2))).continuousAt.continuousWithinAt
  have hBL : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ 1 - r₀ → ‖Φ s‖ ≤ B' * (1 + |s.im|) ^ (-(2 : ℝ)) :=
    fun s hs1 hs2 => hB' s hs1 (by linarith) (houtL s hs2)
  have hL : ∫ t : ℝ, Φ (((1 - r₀ : ℝ) : ℂ) + t * I) = ∫ t : ℝ, Φ ((σ₀ : ℂ) + t * I) :=
    BHB.vertical_integral_shift h1.le Set.countable_empty hcontL
      (fun s hs1 hs2 _ => hdiff s hs1.le (by linarith) (hnotS s (houtL s hs2.le)))
      (by norm_num : (1 : ℝ) < 2) hBL

  have hM := middle_strip_eq_sqInt (Φ := Φ) hr₀
    (fun s hs1 hs2 hs3 => hdiff s (by linarith) (by linarith)
      (hnotS s (fun h => absurd h.2 (not_lt.mpr hs3))))
    (fun s hs => by
      have hs' : max |s.re - 1| |s.im| = r₀ := hs
      have ha : |s.re - 1| ≤ r₀ := hs' ▸ le_max_left _ _
      have hb := abs_le.mp ha
      refine (hdiff s (by linarith [hb.1]) (by linarith [hb.2])
        (hnotS s ?_)).continuousAt.continuousWithinAt
      intro h
      have := max_lt h.1 h.2
      rw [hs'] at this
      exact lt_irrefl _ this)
    (B := B') (fun s hs1 hs2 hs3 => hB' s (by linarith) (by linarith)
      (fun h => absurd h.2 (not_lt.mpr hs3)))
  refine ⟨?_, ?_, ?_⟩
  · exact BHB.integrable_of_strip_bound (σ := c) ⟨h2.le, le_rfl⟩ hcontR
      (by norm_num : (1 : ℝ) < 2) hBR
  · exact BHB.integrable_of_strip_bound (σ := σ₀) ⟨le_rfl, h1.le⟩ hcontL
      (by norm_num : (1 : ℝ) < 2) hBL
  · rw [hR, ← hL]
    exact hM

end BHB.MTP
end
end Src_BHB_MainTP_Contour
