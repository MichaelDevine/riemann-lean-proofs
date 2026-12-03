/- Public analytic layer from Kristian Muri Knausgård's Lean development "A formal proof, assuming the
   Riemann hypothesis, that at least 85.669% of the zeros of the Riemann zeta function are distinct"
   (28 November 2026, Apache-2.0), split by source section into modules for separate compilation.
   NOTICE.md reproduces the original notice and credits and records the one modified line.
   Redistributed by Michael Devine, mike@circumjovial.com, https://circumjovial.com
   SPDX-License-Identifier: Apache-2.0 -/
import PublicLayer025
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section Src_BHB_MainTP_SumN

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real

noncomputable section

namespace BHB.MTP

open BHB.MT

def tfac (ε α ν β : ℂ) (p : ℕ) : ℂ := (1 - thp α ν β p (1 + ε)) * ((p : ℂ) / ((p : ℂ) - 1))

namespace SN

theorem cast_eq_prod_of_squarefree {n : ℕ} (hn : Squarefree n) :
    (n : ℂ) = ∏ p ∈ n.primeFactors, (p : ℂ) := by
  rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hn]

theorem totient_cast_of_squarefree {n : ℕ} (hn : Squarefree n) :
    ((φ n : ℕ) : ℂ) = ∏ p ∈ n.primeFactors, ((p : ℂ) - 1) := by
  have h := TA.totient_cast_of_squarefree hn
  have h2 : (((φ n : ℕ) : ℝ) : ℂ) = ((∏ p ∈ n.primeFactors, ((p : ℝ) - 1) : ℝ) : ℂ) := by rw [h]
  push_cast at h2
  exact h2

end SN

theorem psiN_mul_sq (ε α ν β : ℂ) (n : ℕ) :
    ((μ n : ℂ)) ^ 2 * psiN ε α ν β n * ((((n : ℝ) / φ n : ℝ) : ℂ)) ^ 2
      = (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * ∏ p ∈ n.primeFactors, tfac ε α ν β p := by
  by_cases hn : Squarefree n
  · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne_zero
    have hφ0 : ((φ n : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn.ne_zero)).ne'
    have hpsi : psiN ε α ν β n
        = (∏ p ∈ n.primeFactors, (1 - thp α ν β p (1 + ε))) / (n : ℂ) := by
      unfold psiN
      rw [Finset.prod_div_distrib, ← SN.cast_eq_prod_of_squarefree hn]
    have htf : ∏ p ∈ n.primeFactors, tfac ε α ν β p
        = (∏ p ∈ n.primeFactors, (1 - thp α ν β p (1 + ε))) * ((n : ℂ) / ((φ n : ℕ) : ℂ)) := by
      unfold tfac
      rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, ← SN.cast_eq_prod_of_squarefree hn,
        ← SN.totient_cast_of_squarefree hn]
    rw [hpsi, htf]
    push_cast
    field_simp
  · have h0 : μ n = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hn
    rw [h0]
    simp

namespace SN

theorem norm_cpow_neg_sub_one_le {p : ℕ} (hp : p.Prime) {u : ℂ} (hu : ‖u‖ * Real.log p ≤ 1) :
    ‖(p : ℂ) ^ (-u) - 1‖ ≤ 2 * (‖u‖ * Real.log p) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hlog : Complex.log (p : ℂ) = ((Real.log p : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg p)]
  rw [Complex.cpow_def_of_ne_zero hp0, hlog]
  have hn : ‖((Real.log p : ℝ) : ℂ) * -u‖ = ‖u‖ * Real.log p := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg p),
      mul_comm]
  have h := Complex.norm_exp_sub_one_le (x := ((Real.log p : ℝ) : ℂ) * -u) (by rw [hn]; exact hu)
  rw [hn] at h
  exact h

theorem one_sub_thp_eq {p : ℕ} (hp : p.Prime) (ε α ν β : ℂ) :
    1 - thp α ν β p (1 + ε)
      = (1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-ε)) * (1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-(ε + α)))
          * (1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-(ε + ν + β)))
          / ((1 - (p : ℂ)⁻¹) * (1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-(ε + ν)))) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp1 : (p : ℂ) - 1 ≠ 0 := by
    intro h
    have h' : (p : ℂ) = ((1 : ℕ) : ℂ) := by
      rw [Nat.cast_one]
      linear_combination h
    exact hp.one_lt.ne' (Nat.cast_injective h')
  have hc : ∀ u : ℂ, (p : ℂ) ^ (-(1 + ε) - u) = (p : ℂ)⁻¹ * (p : ℂ) ^ (-(ε + u)) := by
    intro u
    rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hp0]
    congr 1
    ring
  have e1 : (p : ℂ) ^ (-(1 + ε)) = (p : ℂ)⁻¹ * (p : ℂ) ^ (-ε) := by
    have h := hc 0
    rw [sub_zero, add_zero] at h
    exact h
  have e3 : (p : ℂ) ^ (-(1 + ε) - ν - β) = (p : ℂ)⁻¹ * (p : ℂ) ^ (-(ε + ν + β)) := by
    have h := hc (ν + β)
    rw [show -(1 + ε) - (ν + β) = -(1 + ε) - ν - β by ring,
      show ε + (ν + β) = ε + ν + β by ring] at h
    exact h
  have hX : (p : ℂ) / ((p : ℂ) - 1) = (1 - (p : ℂ)⁻¹)⁻¹ := by
    field_simp
  unfold thp
  rw [e1, hc α, e3, hc ν, hX]
  generalize 1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-ε) = a
  generalize 1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-(ε + α)) = b
  generalize 1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-(ε + ν + β)) = c
  generalize 1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-(ε + ν)) = d
  generalize 1 - (p : ℂ)⁻¹ = x
  ring

theorem norm_one_sub_thp_le {ρ : ℝ} {p : ℕ} (hp : p.Prime) (hρ : 0 < ρ)
    (hρp : ρ * Real.log p ≤ 1 / 100) {ε α ν β : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ)
    (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ) : ‖1 - thp α ν β p (1 + ε)‖ ≤ 1 + 1 / (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hlog : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (p : ℝ)⁻¹ := ⟨_, rfl⟩
  have hX0 : 0 < X := by
    rw [hX]
    positivity
  have hX1 : X ≤ 1 / 2 := by
    rw [hX, one_div]
    exact inv_anti₀ (by norm_num) hp2
  have hXc : ((p : ℂ))⁻¹ = ((X : ℝ) : ℂ) := by
    rw [hX]
    push_cast
    rfl
  have key : ∀ u : ℂ, ‖u‖ ≤ 8 * ρ → ‖(p : ℂ) ^ (-u) - 1‖ ≤ 16 / 100 := by
    intro u hu
    have h1 : ‖u‖ * Real.log p ≤ 8 / 100 := by
      calc ‖u‖ * Real.log p ≤ 8 * ρ * Real.log p := mul_le_mul_of_nonneg_right hu hlog
        _ = 8 * (ρ * Real.log p) := by ring
        _ ≤ 8 / 100 := by linarith
    have h := norm_cpow_neg_sub_one_le hp (u := u) (by linarith)
    linarith
  have e : ∀ u : ℂ, 1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-u)
      = ((1 - X : ℝ) : ℂ) - ((X : ℝ) : ℂ) * ((p : ℂ) ^ (-u) - 1) := by
    intro u
    rw [hXc]
    push_cast
    ring
  have hn1 : ‖((1 - X : ℝ) : ℂ)‖ = 1 - X := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hn2 : ∀ u : ℂ, ‖u‖ ≤ 8 * ρ → ‖((X : ℝ) : ℂ) * ((p : ℂ) ^ (-u) - 1)‖ ≤ 16 / 100 * X := by
    intro u hu
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hX0.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (key u hu) hX0.le
  have up : ∀ u : ℂ, ‖u‖ ≤ 8 * ρ →
      ‖1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-u)‖ ≤ (1 - X) + 16 / 100 * X := by
    intro u hu
    rw [e u]
    calc ‖((1 - X : ℝ) : ℂ) - ((X : ℝ) : ℂ) * ((p : ℂ) ^ (-u) - 1)‖
        ≤ ‖((1 - X : ℝ) : ℂ)‖ + ‖((X : ℝ) : ℂ) * ((p : ℂ) ^ (-u) - 1)‖ := norm_sub_le _ _
      _ ≤ (1 - X) + 16 / 100 * X := by
          rw [hn1]
          linarith [hn2 u hu]
  have low : ∀ u : ℂ, ‖u‖ ≤ 8 * ρ →
      (1 - X) - 16 / 100 * X ≤ ‖1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-u)‖ := by
    intro u hu
    rw [e u]
    have h := norm_sub_norm_le ((1 - X : ℝ) : ℂ) (((X : ℝ) : ℂ) * ((p : ℂ) ^ (-u) - 1))
    rw [hn1] at h
    linarith [hn2 u hu]
  have h0 : ‖(1 : ℂ) - (p : ℂ)⁻¹‖ = 1 - X := by
    rw [hXc, ← Complex.ofReal_one, ← Complex.ofReal_sub, hn1]
  have hu1 : ‖ε‖ ≤ 8 * ρ := by linarith
  have hu2 : ‖ε + α‖ ≤ 8 * ρ := (norm_add_le _ _).trans (by linarith)
  have hu4 : ‖ε + ν‖ ≤ 8 * ρ := (norm_add_le _ _).trans (by linarith)
  have hu3 : ‖ε + ν + β‖ ≤ 8 * ρ := (norm_add_le _ _).trans (by linarith [norm_add_le ε ν])
  have a1 := up ε hu1
  have a2 := up _ hu2
  have a3 := up _ hu3
  have a4 := low _ hu4
  have hs : 0 < (1 - X) - 16 / 100 * X := by linarith
  have hd : 0 < ‖1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-(ε + ν))‖ := lt_of_lt_of_le hs a4
  have h1X : 0 < 1 - X := by linarith
  rw [one_sub_thp_eq hp, norm_div, norm_mul, norm_mul, norm_mul, h0, one_div, ← hX,
    div_le_iff₀ (mul_pos h1X hd)]
  have hb : 0 ≤ (1 - X) + 16 / 100 * X := by linarith
  calc ‖1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-ε)‖ * ‖1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-(ε + α))‖
        * ‖1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-(ε + ν + β))‖
      ≤ ((1 - X) + 16 / 100 * X) * ((1 - X) + 16 / 100 * X) * ((1 - X) + 16 / 100 * X) :=
        mul_le_mul (mul_le_mul a1 a2 (norm_nonneg _) hb) a3 (norm_nonneg _) (mul_nonneg hb hb)
    _ ≤ (1 + X) * ((1 - X) * ((1 - X) - 16 / 100 * X)) := by
        nlinarith [mul_nonneg hX0.le (sq_nonneg (X - 1 / 2)),
          mul_nonneg hX0.le (by linarith : (0 : ℝ) ≤ 1 / 2 - X)]
    _ ≤ (1 + X) * ((1 - X) * ‖1 - (p : ℂ)⁻¹ * (p : ℂ) ^ (-(ε + ν))‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a4 h1X.le) (by linarith)

end SN

theorem norm_psiN_le : ∃ y₀ : ℝ, ∀ y ≥ y₀, ∀ ρ : ℝ, 0 < ρ → ρ * Real.log y ≤ 1 / 100 →
    ∀ ε α ν β : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ∀ n : ℕ, Squarefree n →
    (n : ℝ) ≤ y → ‖psiN ε α ν β n‖ ≤ pprod (fun p => 1 / (p : ℝ)) n / n := by
  refine ⟨1, fun y _ ρ hρ hρy ε α ν β hε hα hν hβ n hn hny => ?_⟩
  unfold psiN pprod
  rw [norm_prod, TA.cast_eq_prod_of_squarefree hn, ← Finset.prod_div_distrib]
  refine Finset.prod_le_prod (fun p _ => norm_nonneg _) fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpn : p ≤ n :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hn.ne_zero) (Nat.dvd_of_mem_primeFactors hp)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hpy : (p : ℝ) ≤ y := le_trans (by exact_mod_cast hpn) hny
  have hlog : Real.log p ≤ Real.log y := Real.log_le_log hp0 hpy
  have hρp : ρ * Real.log p ≤ 1 / 100 := (mul_le_mul_of_nonneg_left hlog hρ.le).trans hρy
  rw [norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (SN.norm_one_sub_thp_le hpp hρ hρp hε hα hν hβ) hp0.le

namespace SN

def Gm (ly : ℝ) (ε α ν β w : ℂ) (u : ℝ) : ℂ :=
  AAm ly (ε + w) (ly - u) * QQm ly ε α ν β w (ly - u)

theorem contDiff_Gm (ly : ℝ) (ε α ν β w : ℂ) : ContDiff ℝ 1 (Gm ly ε α ν β w) := by
  have h : ContDiff ℝ 1 (fun u : ℝ => ly - u) := contDiff_const.sub contDiff_id
  exact ((contDiff_AAm ly (ε + w)).comp h).mul ((contDiff_QQm ly ε α ν β w).comp h)

theorem hasDerivAt_Gm (ly : ℝ) (ε α ν β w : ℂ) (u : ℝ) :
    HasDerivAt (Gm ly ε α ν β w)
      (-(deriv (AAm ly (ε + w)) (ly - u)) * QQm ly ε α ν β w (ly - u)
        + AAm ly (ε + w) (ly - u) * -(deriv (QQm ly ε α ν β w) (ly - u))) u := by
  have h : HasDerivAt (fun u : ℝ => ly - u) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub ly
  have hA : HasDerivAt (AAm ly (ε + w)) (deriv (AAm ly (ε + w)) (ly - u)) (ly - u) :=
    ((contDiff_AAm ly (ε + w)).differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hQ : HasDerivAt (QQm ly ε α ν β w) (deriv (QQm ly ε α ν β w) (ly - u)) (ly - u) :=
    ((contDiff_QQm ly ε α ν β w).differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hA' := hA.scomp u h
  have hQ' := hQ.scomp u h
  have hm := hA'.mul hQ'
  refine hm.congr_deriv ?_
  simp only [neg_smul, one_smul, Function.comp_apply]

end SN

theorem main_sum : ∃ C y₀ : ℝ, 0 ≤ C ∧ ∀ y ≥ y₀, ∀ ρ : ℝ, 0 < ρ →
    ρ * Real.log y ≤ 1 / 100 → ∀ ε α ν β w : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ →
    ‖w‖ ≤ ρ →
    ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ)
          * (∏ p ∈ n.primeFactors, tfac ε α ν β p)
          * (AAm (Real.log y) (ε + w) (Real.log (y / n))
              * QQm (Real.log y) ε α ν β w (Real.log (y / n)))
        - SSlead (Real.log y) ε α ν β w‖ ≤ C / Real.log y ^ 2 := by
  obtain ⟨K₀, hK₀⟩ := norm_tfac_sub_one_le
  obtain ⟨C, hC0, hC⟩ := sum_sqfree_weight K₀
  refine ⟨C * 18, Real.exp 1, by positivity, fun y hy ρ hρ hρy ε α ν β w hε hα hν hβ hw => ?_⟩
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hy
  have hly : 1 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le hy0]
    exact hy
  obtain ⟨ly, hlydef⟩ : ∃ ly : ℝ, ly = Real.log y := ⟨_, rfl⟩
  rw [← hlydef] at hly hρy ⊢
  have hly0 : 0 < ly := by linarith
  have hlam : ‖ε + w‖ * ly ≤ 1 := by
    have h1 : ‖ε + w‖ ≤ 7 * ρ := (norm_add_le _ _).trans (by linarith)
    calc ‖ε + w‖ * ly ≤ 7 * ρ * ly := mul_le_mul_of_nonneg_right h1 hly0.le
      _ = 7 * (ρ * ly) := by ring
      _ ≤ 1 := by linarith
  have ht : ∀ p : ℕ, p.Prime → Real.log p ≤ ly →
      ‖tfac ε α ν β p - 1‖ ≤ K₀ * ρ * Real.log p / p := by
    intro p hp hpl
    exact hK₀ ρ p hp hρ ((mul_le_mul_of_nonneg_left hpl hρ.le).trans hρy) ε α ν β hε hα hν hβ
  have hV : ly ∈ Set.Icc 0 ly := ⟨hly0.le, le_rfl⟩
  have hmem : ∀ v ∈ Set.Icc 0 ly, ly - v ∈ Set.Icc 0 ly := by
    intro v hv
    exact ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hG0 : ∀ v ∈ Set.Icc 0 ly, ‖SN.Gm ly ε α ν β w v‖ ≤ 6 / ly ^ 2 := by
    intro v hv
    have h1 := norm_AAm_le hly hlam (hmem v hv)
    have h2 := norm_QQm_le hly hρ hρy hε hα hν hβ hw (hmem v hv)
    unfold SN.Gm
    rw [norm_mul]
    calc ‖AAm ly (ε + w) (ly - v)‖ * ‖QQm ly ε α ν β w (ly - v)‖
        ≤ 3 / ly * (2 / ly) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = 6 / ly ^ 2 := by
          field_simp
          norm_num
  have hG1 : ∀ v ∈ Set.Icc 0 ly, ‖deriv (SN.Gm ly ε α ν β w) v‖ ≤ 12 / ly ^ 3 := by
    intro v hv
    have h1 := norm_AAm_le hly hlam (hmem v hv)
    have h2 := norm_QQm_le hly hρ hρy hε hα hν hβ hw (hmem v hv)
    have h3 := norm_deriv_AAm_le hly hlam (hmem v hv)
    have h4 := norm_deriv_QQm_le hly hρ hρy hε hα hν hβ hw (hmem v hv)
    rw [(SN.hasDerivAt_Gm ly ε α ν β w v).deriv]
    calc ‖-(deriv (AAm ly (ε + w)) (ly - v)) * QQm ly ε α ν β w (ly - v)
          + AAm ly (ε + w) (ly - v) * -(deriv (QQm ly ε α ν β w) (ly - v))‖
        ≤ ‖deriv (AAm ly (ε + w)) (ly - v)‖ * ‖QQm ly ε α ν β w (ly - v)‖
          + ‖AAm ly (ε + w) (ly - v)‖ * ‖deriv (QQm ly ε α ν β w) (ly - v)‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_neg, norm_neg]
      _ ≤ 3 / ly ^ 2 * (2 / ly) + 3 / ly * (2 / ly ^ 2) :=
          add_le_add (mul_le_mul h3 h2 (norm_nonneg _) (by positivity))
            (mul_le_mul h1 h4 (norm_nonneg _) (by positivity))
      _ = 12 / ly ^ 3 := by
          field_simp
          norm_num
  have key := hC ly ρ hly hρ hρy (tfac ε α ν β) ht ly hV (SN.Gm ly ε α ν β w)
    (SN.contDiff_Gm ly ε α ν β w) (6 / ly ^ 2) (12 / ly ^ 3) hG0 hG1
  have hexp : Real.exp ly = y := by
    rw [hlydef, Real.exp_log hy0]
  have hint : ∫ v in (0 : ℝ)..ly, SN.Gm ly ε α ν β w v = SSlead ly ε α ν β w :=
    (SSlead_eq_integral_reflect ly ε α ν β w).symm
  rw [hexp, hint] at key
  have hsum : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ)
        * (∏ p ∈ n.primeFactors, tfac ε α ν β p)
        * (AAm ly (ε + w) (Real.log (y / n)) * QQm ly ε α ν β w (Real.log (y / n)))
      = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ)
        * (∏ p ∈ n.primeFactors, tfac ε α ν β p) * SN.Gm ly ε α ν β w (Real.log n) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    unfold SN.Gm
    rw [Real.log_div hy0.ne' hn0.ne', ← hlydef]
  rw [hsum]
  refine key.trans (le_of_eq ?_)
  field_simp
  ring

def errA (y : ℝ) (n : ℕ) : ℝ :=
  mobiusF (1 / 32) n * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2)

def errQ (y ρ : ℝ) (n : ℕ) : ℝ :=
  errA y n + (n : ℝ) / φ n * (1 + varpi n) * ρ / Real.log y

namespace SN

theorem log_le_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.sqrt (Real.sqrt x) := ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [ht]
    exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx)
  have h1 : t ^ 2 = Real.sqrt x := by
    rw [ht]
    exact Real.sq_sqrt (Real.sqrt_nonneg x)
  have h2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have h3 : t ^ 4 = x := by
    calc t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = x := by rw [h1, h2]
  have h4 : Real.log x = 4 * Real.log t := by
    rw [← h3, Real.log_pow]
    norm_num
  have h5 : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht0
  rw [h4, ← h1]
  nlinarith [sq_nonneg (t - 2)]

theorem sum_primes_log_div_le (N : ℕ) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p / ((p : ℝ) - 1) / p ≤ 6 := by
  have h3 := sum_primes_inv_mul_sqrt_le N
  calc ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p / ((p : ℝ) - 1) / p
      ≤ ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, 2 * (1 / ((p : ℝ) * Real.sqrt p)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpp : p.Prime := (Finset.mem_filter.mp hp).2
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
        have hp0 : (0 : ℝ) < p := by linarith
        have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        have hs : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
        have hss : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0.le
        have h := log_le_sqrt hp0
        rw [div_div, mul_one_div, div_le_div_iff₀ (mul_pos hp1 hp0) (mul_pos hp0 hs)]
        calc Real.log p * ((p : ℝ) * Real.sqrt p)
            ≤ Real.sqrt p * ((p : ℝ) * Real.sqrt p) :=
              mul_le_mul_of_nonneg_right h (by positivity)
          _ = (p : ℝ) * (Real.sqrt p * Real.sqrt p) := by ring
          _ = (p : ℝ) * p := by rw [hss]
          _ ≤ 2 * (((p : ℝ) - 1) * p) := by nlinarith
    _ = 2 * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, 1 / ((p : ℝ) * Real.sqrt p) := by
        rw [Finset.mul_sum]
    _ ≤ 6 := by linarith

theorem exists_tame_W : ∃ (a : ℝ) (g : ℕ → ℝ), TameWt a g ∧ ∀ k : ℕ, 1 ≤ k →
    pprod (fun p => 1 / (p : ℝ)) k * ((k : ℝ) / φ k) ^ 2 * mobiusF (1 / 32) k ^ 2
      = pprod g k := by
  have t := (((tameWt_inv.add_mul tameWt_div_totient).add_mul tameWt_div_totient).add_mul
    tameWt_mobiusF).add_mul tameWt_mobiusF
  refine ⟨_, _, t, fun k hk => ?_⟩
  rw [pow_two, pow_two, div_totient_eq_pprod hk, mobiusF_eq_pprod, ← mul_assoc, ← mul_assoc,
    pprod_mul_pprod, pprod_mul_pprod, pprod_mul_pprod, pprod_mul_pprod]

theorem err_alg {N F x u P : ℝ} (hN : 1 ≤ N) (hF : 1 ≤ F) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hP : 0 ≤ P) :
    N * (F * (x * u + u ^ 2) + (F * (x * u + u ^ 2) + N * P * u)) * u
        + F * (x * u + u ^ 2) * (F * (x * u + u ^ 2) + N * P * u)
      ≤ N ^ 2 * F ^ 2 * (4 * (x * u ^ 2) + 4 * u ^ 3 + 3 * (P * u ^ 2)) := by
  have hN0 : 0 ≤ N := by linarith
  have hF0 : 0 ≤ F := by linarith
  have hNF : 1 ≤ N * F := by nlinarith
  have hN2 : 1 ≤ N ^ 2 := by nlinarith
  have hF2 : 1 ≤ F ^ 2 := by nlinarith
  have h1 : N * F ≤ N ^ 2 * F ^ 2 := by nlinarith
  have h2 : N ^ 2 ≤ N ^ 2 * F ^ 2 := by nlinarith
  have h3 : F ^ 2 ≤ N ^ 2 * F ^ 2 := by nlinarith
  have hq : 0 ≤ x * u ^ 2 + u ^ 3 := by positivity
  have hPu : 0 ≤ P * u ^ 2 := by positivity
  have b1 : 2 * (N * F) * (x * u ^ 2 + u ^ 3) ≤ 2 * (N ^ 2 * F ^ 2) * (x * u ^ 2 + u ^ 3) :=
    mul_le_mul_of_nonneg_right (by linarith) hq
  have b2 : N ^ 2 * (P * u ^ 2) ≤ N ^ 2 * F ^ 2 * (P * u ^ 2) :=
    mul_le_mul_of_nonneg_right h2 hPu
  have b3a : (x * u + u ^ 2) ^ 2 ≤ 2 * (x * u ^ 2) + 2 * u ^ 3 := by
    have h : (x + u) ^ 2 ≤ 2 * x + 2 * u := by
      nlinarith [sq_nonneg (x - u), mul_nonneg hx0 (sub_nonneg.mpr hx1),
        mul_nonneg hu0 (sub_nonneg.mpr hu1)]
    calc (x * u + u ^ 2) ^ 2 = u ^ 2 * (x + u) ^ 2 := by ring
      _ ≤ u ^ 2 * (2 * x + 2 * u) := mul_le_mul_of_nonneg_left h (sq_nonneg u)
      _ = 2 * (x * u ^ 2) + 2 * u ^ 3 := by ring
  have b3 : F ^ 2 * (x * u + u ^ 2) ^ 2 ≤ N ^ 2 * F ^ 2 * (2 * (x * u ^ 2) + 2 * u ^ 3) :=
    mul_le_mul h3 b3a (sq_nonneg _) (by positivity)
  have b4 : N * F * (P * u ^ 2 * (x + u)) ≤ N ^ 2 * F ^ 2 * (2 * (P * u ^ 2)) := by
    refine mul_le_mul h1 ?_ (by positivity) (by positivity)
    calc P * u ^ 2 * (x + u) ≤ P * u ^ 2 * 2 := mul_le_mul_of_nonneg_left (by linarith) hPu
      _ = 2 * (P * u ^ 2) := by ring
  calc N * (F * (x * u + u ^ 2) + (F * (x * u + u ^ 2) + N * P * u)) * u
        + F * (x * u + u ^ 2) * (F * (x * u + u ^ 2) + N * P * u)
      = 2 * (N * F) * (x * u ^ 2 + u ^ 3) + N ^ 2 * (P * u ^ 2)
          + F ^ 2 * (x * u + u ^ 2) ^ 2 + N * F * (P * u ^ 2 * (x + u)) := by ring
    _ ≤ 2 * (N ^ 2 * F ^ 2) * (x * u ^ 2 + u ^ 3) + N ^ 2 * F ^ 2 * (P * u ^ 2)
          + N ^ 2 * F ^ 2 * (2 * (x * u ^ 2) + 2 * u ^ 3)
          + N ^ 2 * F ^ 2 * (2 * (P * u ^ 2)) := by linarith
    _ = N ^ 2 * F ^ 2 * (4 * (x * u ^ 2) + 4 * u ^ 3 + 3 * (P * u ^ 2)) := by ring

theorem varpi_nonneg (n : ℕ) : 0 ≤ varpi n := by
  unfold varpi
  refine Finset.sum_nonneg fun p hp => ?_
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
  exact div_nonneg (Real.log_natCast_nonneg p) (by linarith)

theorem one_le_div_totient {n : ℕ} (hn : 1 ≤ n) : 1 ≤ (n : ℝ) / φ n := by
  have hφ : (0 : ℝ) < φ n := by exact_mod_cast Nat.totient_pos.mpr hn
  rw [le_div_iff₀ hφ, one_mul]
  exact_mod_cast Nat.totient_le n

theorem errA_nonneg {y : ℝ} (hy : 1 ≤ y) (n : ℕ) : 0 ≤ errA y n := by
  unfold errA
  have h1 : 0 ≤ Real.log y := Real.log_nonneg hy
  have h2 : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) := Real.rpow_nonneg (by positivity) _
  have h3 := (mobiusF_pos (δ := 1 / 32) (by norm_num) n).le
  positivity

theorem errA_le_errQ {y ρ : ℝ} (hy : 1 ≤ y) (hρ : 0 ≤ ρ) (n : ℕ) : errA y n ≤ errQ y ρ n := by
  unfold errQ
  have h1 : 0 ≤ Real.log y := Real.log_nonneg hy
  have h2 := varpi_nonneg n
  have h3 : 0 ≤ (n : ℝ) / φ n * (1 + varpi n) * ρ / Real.log y := by positivity
  linarith

end SN

theorem error_sum : ∃ C y₀ : ℝ, 0 ≤ C ∧ ∀ y ≥ y₀, ∀ ρ : ℝ, 0 < ρ → ρ * Real.log y ≤ 1 / 100 →
    ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (μ n : ℝ) ^ 2 * (pprod (fun p => 1 / (p : ℝ)) n / n)
        * ((n : ℝ) / φ n * (errA y n + errQ y ρ n) / Real.log y + errA y n * errQ y ρ n)
      ≤ C / Real.log y ^ 2 := by
  obtain ⟨a, g, hg, hgk⟩ := SN.exists_tame_W
  obtain ⟨A₁, h1⟩ := sum_sqfree_tame_rpow a (δ := 1 / 32) (by norm_num) (by norm_num)
  obtain ⟨A₂, hA₂, h2⟩ := sum_sqfree_tame a
  obtain ⟨A₃, hA₃, h3⟩ := sum_sqfree_tame_additive a
  refine ⟨4 * |A₁| + 9 * A₂ + A₃, Real.exp 1, by positivity, fun y hy ρ hρ hρy => ?_⟩
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hy
  have hy1 : 1 ≤ y := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hy
  have hly : 1 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le hy0]
    exact hy
  have hg0 : ∀ p : ℕ, p.Prime → 0 ≤ g p := fun p hp => (hg p hp).1
  obtain ⟨ly, hlydef⟩ : ∃ ly : ℝ, ly = Real.log y := ⟨_, rfl⟩
  obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = ly⁻¹ := ⟨_, rfl⟩
  have hly0 : 0 < ly := by rw [hlydef]; linarith
  have hly1 : 1 ≤ ly := by rw [hlydef]; exact hly
  have hu0 : 0 < u := by rw [hudef]; positivity
  have hu1 : u ≤ 1 := by rw [hudef]; exact inv_le_one_of_one_le₀ hly1
  have huly : u * ly = 1 := by rw [hudef]; exact inv_mul_cancel₀ hly0.ne'
  have hyp : 0 < y ^ (1 / 32 : ℝ) := Real.rpow_pos_of_pos hy0 _
  have hf : ∀ p : ℕ, 0 ≤ Real.log p / ((p : ℝ) - 1) := by
    intro p
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
      exact div_nonneg (Real.log_natCast_nonneg p) (by linarith)
  have a1 := h1 g hg y hy1
  have a2 := h2 g hg y hy1
  have a3 := h3 g hg (fun p => Real.log p / ((p : ℝ) - 1)) hf y hy1
  have a4 := SN.sum_primes_log_div_le ⌊y⌋₊
  rw [← hlydef] at a2 a3

  have term : ∀ n ∈ Finset.Icc 1 ⌊y⌋₊,
      (μ n : ℝ) ^ 2 * (pprod (fun p => 1 / (p : ℝ)) n / n)
        * ((n : ℝ) / φ n * (errA y n + errQ y ρ n) / Real.log y + errA y n * errQ y ρ n)
      ≤ 4 * u ^ 2 * (y ^ (1 / 32 : ℝ))⁻¹
            * ((μ n : ℝ) ^ 2 * pprod g n * (n : ℝ) ^ ((1 / 32 : ℝ) - 1))
        + (4 * u ^ 3 + 3 * ρ * u ^ 2) * ((μ n : ℝ) ^ 2 / φ n * pprod g n)
        + 3 * ρ * u ^ 2 * ((μ n : ℝ) ^ 2 / φ n * pprod g n
            * ∑ p ∈ n.primeFactors, Real.log p / ((p : ℝ) - 1)) := by
    intro n hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hny : (n : ℝ) ≤ y := le_trans (by exact_mod_cast hnN) (Nat.floor_le hy0.le)
    have hφ : (0 : ℝ) < φ n := by exact_mod_cast Nat.totient_pos.mpr hn1
    have hφn : ((φ n : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.totient_le n
    have hN := SN.one_le_div_totient hn1
    have hF := one_le_mobiusF (δ := 1 / 32) (by norm_num) n
    have hW1 : 0 ≤ pprod (fun p => 1 / (p : ℝ)) n :=
      pprod_nonneg (fun p _ => by positivity) n
    have hW : 0 ≤ pprod g n := pprod_nonneg hg0 n
    have hx0 : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) := Real.rpow_nonneg (by positivity) _
    have hx1 : ((n : ℝ) / y) ^ (1 / 32 : ℝ) ≤ 1 :=
      Real.rpow_le_one (by positivity) ((div_le_one hy0).mpr hny) (by norm_num)
    have hvp := SN.varpi_nonneg n
    have hP : 0 ≤ (1 + varpi n) * ρ := by positivity
    have hμ : 0 ≤ (μ n : ℝ) ^ 2 := sq_nonneg _
    have e0 : (n : ℝ) / φ n * (errA y n + errQ y ρ n) / Real.log y + errA y n * errQ y ρ n
        = (n : ℝ) / φ n * (mobiusF (1 / 32) n * (((n : ℝ) / y) ^ (1 / 32 : ℝ) * u + u ^ 2)
              + (mobiusF (1 / 32) n * (((n : ℝ) / y) ^ (1 / 32 : ℝ) * u + u ^ 2)
                + (n : ℝ) / φ n * ((1 + varpi n) * ρ) * u)) * u
            + mobiusF (1 / 32) n * (((n : ℝ) / y) ^ (1 / 32 : ℝ) * u + u ^ 2)
              * (mobiusF (1 / 32) n * (((n : ℝ) / y) ^ (1 / 32 : ℝ) * u + u ^ 2)
                + (n : ℝ) / φ n * ((1 + varpi n) * ρ) * u) := by
      unfold errQ errA
      rw [← hlydef, hudef]
      ring
    have e1 := SN.err_alg hN hF hx0 hx1 hu0.le hu1 hP
    have e2 : ((n : ℝ) / y) ^ (1 / 32 : ℝ) / n
        = (y ^ (1 / 32 : ℝ))⁻¹ * (n : ℝ) ^ ((1 / 32 : ℝ) - 1) := by
      rw [Real.div_rpow hn0.le hy0.le, Real.rpow_sub_one hn0.ne']
      field_simp
    have e3 : (μ n : ℝ) ^ 2 * pprod g n / n ≤ (μ n : ℝ) ^ 2 / φ n * pprod g n := by
      calc (μ n : ℝ) ^ 2 * pprod g n / n ≤ (μ n : ℝ) ^ 2 * pprod g n / φ n :=
            div_le_div_of_nonneg_left (mul_nonneg hμ hW) hφ hφn
        _ = (μ n : ℝ) ^ 2 / φ n * pprod g n := by ring
    have hc1 : 0 ≤ 4 * u ^ 3 + 3 * ρ * u ^ 2 := by positivity
    have hc2 : 0 ≤ 3 * ρ * u ^ 2 * varpi n := by positivity
    rw [e0]
    calc (μ n : ℝ) ^ 2 * (pprod (fun p => 1 / (p : ℝ)) n / n)
          * ((n : ℝ) / φ n * (mobiusF (1 / 32) n * (((n : ℝ) / y) ^ (1 / 32 : ℝ) * u + u ^ 2)
              + (mobiusF (1 / 32) n * (((n : ℝ) / y) ^ (1 / 32 : ℝ) * u + u ^ 2)
                + (n : ℝ) / φ n * ((1 + varpi n) * ρ) * u)) * u
            + mobiusF (1 / 32) n * (((n : ℝ) / y) ^ (1 / 32 : ℝ) * u + u ^ 2)
              * (mobiusF (1 / 32) n * (((n : ℝ) / y) ^ (1 / 32 : ℝ) * u + u ^ 2)
                + (n : ℝ) / φ n * ((1 + varpi n) * ρ) * u))
        ≤ (μ n : ℝ) ^ 2 * (pprod (fun p => 1 / (p : ℝ)) n / n)
          * (((n : ℝ) / φ n) ^ 2 * mobiusF (1 / 32) n ^ 2
            * (4 * (((n : ℝ) / y) ^ (1 / 32 : ℝ) * u ^ 2) + 4 * u ^ 3
              + 3 * ((1 + varpi n) * ρ * u ^ 2))) :=
          mul_le_mul_of_nonneg_left e1 (mul_nonneg hμ (div_nonneg hW1 hn0.le))
      _ = 4 * u ^ 2 * ((μ n : ℝ) ^ 2 * pprod g n * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / n))
          + (4 * u ^ 3 + 3 * ρ * u ^ 2) * ((μ n : ℝ) ^ 2 * pprod g n / n)
          + 3 * ρ * u ^ 2 * varpi n * ((μ n : ℝ) ^ 2 * pprod g n / n) := by
          rw [← hgk n hn1]
          ring
      _ ≤ 4 * u ^ 2 * ((μ n : ℝ) ^ 2 * pprod g n
              * ((y ^ (1 / 32 : ℝ))⁻¹ * (n : ℝ) ^ ((1 / 32 : ℝ) - 1)))
          + (4 * u ^ 3 + 3 * ρ * u ^ 2) * ((μ n : ℝ) ^ 2 / φ n * pprod g n)
          + 3 * ρ * u ^ 2 * varpi n * ((μ n : ℝ) ^ 2 / φ n * pprod g n) := by
          rw [e2]
          exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left e3 hc1))
            (mul_le_mul_of_nonneg_left e3 hc2)
      _ = 4 * u ^ 2 * (y ^ (1 / 32 : ℝ))⁻¹
            * ((μ n : ℝ) ^ 2 * pprod g n * (n : ℝ) ^ ((1 / 32 : ℝ) - 1))
          + (4 * u ^ 3 + 3 * ρ * u ^ 2) * ((μ n : ℝ) ^ 2 / φ n * pprod g n)
          + 3 * ρ * u ^ 2 * ((μ n : ℝ) ^ 2 / φ n * pprod g n
              * ∑ p ∈ n.primeFactors, Real.log p / ((p : ℝ) - 1)) := by
          unfold varpi
          ring
  have hc1 : 0 ≤ 4 * u ^ 3 + 3 * ρ * u ^ 2 := by positivity
  have hc2 : 0 ≤ 3 * ρ * u ^ 2 := by positivity
  have hc0 : 0 ≤ 4 * u ^ 2 * (y ^ (1 / 32 : ℝ))⁻¹ := by positivity
  have hρ1 : ρ * (1 + ly) ≤ 2 / 100 := by
    rw [← hlydef] at hρy
    nlinarith
  have hu3 : u ^ 3 * (1 + ly) ≤ 2 * u ^ 2 := by
    have h : u ^ 3 * (1 + ly) = u ^ 3 + u ^ 2 * (u * ly) := by ring
    rw [h, huly]
    nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu1)]
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  have b1 : 4 * u ^ 2 * (y ^ (1 / 32 : ℝ))⁻¹ * (A₁ * y ^ (1 / 32 : ℝ)) ≤ 4 * |A₁| * u ^ 2 := by
    have h : 4 * u ^ 2 * (y ^ (1 / 32 : ℝ))⁻¹ * (A₁ * y ^ (1 / 32 : ℝ)) = 4 * A₁ * u ^ 2 := by
      field_simp
    rw [h]
    nlinarith [le_abs_self A₁]
  have b2 : (4 * u ^ 3 + 3 * ρ * u ^ 2) * (A₂ * (1 + ly)) ≤ 9 * A₂ * u ^ 2 := by
    have h : (4 * u ^ 3 + 3 * ρ * u ^ 2) * (A₂ * (1 + ly))
        = A₂ * (4 * (u ^ 3 * (1 + ly)) + 3 * u ^ 2 * (ρ * (1 + ly))) := by ring
    rw [h]
    have h' : 4 * (u ^ 3 * (1 + ly)) + 3 * u ^ 2 * (ρ * (1 + ly)) ≤ 9 * u ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hρ1 hu2]
    calc A₂ * (4 * (u ^ 3 * (1 + ly)) + 3 * u ^ 2 * (ρ * (1 + ly))) ≤ A₂ * (9 * u ^ 2) :=
          mul_le_mul_of_nonneg_left h' hA₂
      _ = 9 * A₂ * u ^ 2 := by ring
  have b3 : 3 * ρ * u ^ 2 * (A₃ * (1 + ly) * 6) ≤ A₃ * u ^ 2 := by
    have h : 3 * ρ * u ^ 2 * (A₃ * (1 + ly) * 6) = A₃ * u ^ 2 * (18 * (ρ * (1 + ly))) := by ring
    rw [h]
    calc A₃ * u ^ 2 * (18 * (ρ * (1 + ly))) ≤ A₃ * u ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hA₃ hu2)
      _ = A₃ * u ^ 2 := by ring
  have a3' : ∑ k ∈ Finset.Icc 1 ⌊y⌋₊, (μ k : ℝ) ^ 2 / φ k * pprod g k
        * ∑ p ∈ k.primeFactors, Real.log p / ((p : ℝ) - 1) ≤ A₃ * (1 + ly) * 6 :=
    a3.trans (mul_le_mul_of_nonneg_left a4 (mul_nonneg hA₃ (by linarith)))
  calc ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (μ n : ℝ) ^ 2 * (pprod (fun p => 1 / (p : ℝ)) n / n)
        * ((n : ℝ) / φ n * (errA y n + errQ y ρ n) / Real.log y + errA y n * errQ y ρ n)
      ≤ ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (4 * u ^ 2 * (y ^ (1 / 32 : ℝ))⁻¹
            * ((μ n : ℝ) ^ 2 * pprod g n * (n : ℝ) ^ ((1 / 32 : ℝ) - 1))
        + (4 * u ^ 3 + 3 * ρ * u ^ 2) * ((μ n : ℝ) ^ 2 / φ n * pprod g n)
        + 3 * ρ * u ^ 2 * ((μ n : ℝ) ^ 2 / φ n * pprod g n
            * ∑ p ∈ n.primeFactors, Real.log p / ((p : ℝ) - 1))) := Finset.sum_le_sum term
    _ = 4 * u ^ 2 * (y ^ (1 / 32 : ℝ))⁻¹
          * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (μ n : ℝ) ^ 2 * pprod g n * (n : ℝ) ^ ((1 / 32 : ℝ) - 1)
        + (4 * u ^ 3 + 3 * ρ * u ^ 2) * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (μ n : ℝ) ^ 2 / φ n * pprod g n
        + 3 * ρ * u ^ 2 * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (μ n : ℝ) ^ 2 / φ n * pprod g n
            * ∑ p ∈ n.primeFactors, Real.log p / ((p : ℝ) - 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum]
    _ ≤ 4 * u ^ 2 * (y ^ (1 / 32 : ℝ))⁻¹ * (A₁ * y ^ (1 / 32 : ℝ))
        + (4 * u ^ 3 + 3 * ρ * u ^ 2) * (A₂ * (1 + ly))
        + 3 * ρ * u ^ 2 * (A₃ * (1 + ly) * 6) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left a1 hc0)
          (mul_le_mul_of_nonneg_left a2 hc1)) (mul_le_mul_of_nonneg_left a3' hc2)
    _ ≤ 4 * |A₁| * u ^ 2 + 9 * A₂ * u ^ 2 + A₃ * u ^ 2 := add_le_add (add_le_add b1 b2) b3
    _ = (4 * |A₁| + 9 * A₂ + A₃) / Real.log y ^ 2 := by
        rw [← hlydef, hudef]
        ring

namespace SN

theorem err_comb {K a1 a2 EA EQ N l : ℝ} (hK : 0 ≤ K) (ha2 : 0 ≤ a2)
    (h1 : a1 ≤ K * EA) (h2 : a2 ≤ K * EQ) (hEA : 0 ≤ EA) (hEQ : 0 ≤ EQ) (hN : 0 ≤ N)
    (hl : 0 < l) :
    a1 * N * (2 / l) + N * (3 / l) * a2 + a1 * a2
      ≤ (3 * K + K ^ 2) * (N * (EA + EQ) / l + EA * EQ) := by
  simp only [div_eq_mul_inv]
  have hu : 0 ≤ l⁻¹ := inv_nonneg.mpr hl.le
  generalize l⁻¹ = u at hu ⊢
  have b1 : a1 * N * (2 * u) ≤ K * EA * N * (2 * u) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hN) (by positivity)
  have b2 : N * (3 * u) * a2 ≤ N * (3 * u) * (K * EQ) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have b3 : a1 * a2 ≤ K * EA * (K * EQ) := mul_le_mul h1 h2 ha2 (by positivity)
  have b4 : 0 ≤ K * EA * N * u + K ^ 2 * N * (EA + EQ) * u + 3 * K * EA * EQ := by positivity
  linarith

theorem term_le {m ψ a q N A Q : ℂ} {mr ψr Nr l K EA EQ : ℝ} (hm : ‖m‖ = mr) (hmr : 0 ≤ mr)
    (hψ : ‖ψ‖ ≤ ψr) (hN : ‖N‖ = Nr) (hNr : 0 ≤ Nr) (hl : 0 < l) (hA : ‖A‖ ≤ 3 / l)
    (hQ : ‖Q‖ ≤ 2 / l) (hK : 0 ≤ K) (hEA : 0 ≤ EA) (hEQ : 0 ≤ EQ)
    (h1 : ‖a - N * A‖ ≤ K * EA) (h2 : ‖q - N * Q‖ ≤ K * EQ) :
    ‖m * ψ * a * q - m * ψ * N ^ 2 * (A * Q)‖
      ≤ (3 * K + K ^ 2) * (mr * ψr * (Nr * (EA + EQ) / l + EA * EQ)) := by
  have hψr : 0 ≤ ψr := (norm_nonneg _).trans hψ
  have e : m * ψ * a * q - m * ψ * N ^ 2 * (A * Q)
      = m * ψ * ((a - N * A) * N * Q + N * A * (q - N * Q) + (a - N * A) * (q - N * Q)) := by
    ring
  have hX : ‖(a - N * A) * N * Q + N * A * (q - N * Q) + (a - N * A) * (q - N * Q)‖
      ≤ ‖a - N * A‖ * Nr * (2 / l) + Nr * (3 / l) * ‖q - N * Q‖
        + ‖a - N * A‖ * ‖q - N * Q‖ := by
    refine (norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_mul_le _ _))
    · rw [norm_mul ((a - N * A) * N) Q, norm_mul (a - N * A) N, hN]
      exact mul_le_mul_of_nonneg_left hQ (mul_nonneg (norm_nonneg _) hNr)
    · rw [norm_mul (N * A) (q - N * Q), norm_mul N A, hN]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hNr) (norm_nonneg _)
  have hc := err_comb hK (norm_nonneg _) h1 h2 hEA hEQ hNr hl
  rw [e, norm_mul (m * ψ), norm_mul m ψ, hm]
  calc mr * ‖ψ‖ * ‖(a - N * A) * N * Q + N * A * (q - N * Q) + (a - N * A) * (q - N * Q)‖
      ≤ mr * ψr * ((3 * K + K ^ 2) * (Nr * (EA + EQ) / l + EA * EQ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hψ hmr) (hX.trans hc) (norm_nonneg _)
          (mul_nonneg hmr hψr)
    _ = (3 * K + K ^ 2) * (mr * ψr * (Nr * (EA + EQ) / l + EA * EQ)) := by ring

theorem norm_sum_sub_le (I : Finset ℕ) (X M : ℕ → ℂ) (E : ℕ → ℝ) (S : ℂ) {c B D : ℝ}
    (hc : 0 ≤ c) (hterm : ∀ n ∈ I, ‖X n - M n‖ ≤ c * E n) (hmain : ‖∑ n ∈ I, M n - S‖ ≤ B)
    (hE : ∑ n ∈ I, E n ≤ D) : ‖∑ n ∈ I, X n - S‖ ≤ c * D + B := by
  have e : ∑ n ∈ I, X n - S = ∑ n ∈ I, (X n - M n) + (∑ n ∈ I, M n - S) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [e]
  calc ‖∑ n ∈ I, (X n - M n) + (∑ n ∈ I, M n - S)‖
      ≤ ‖∑ n ∈ I, (X n - M n)‖ + ‖∑ n ∈ I, M n - S‖ := norm_add_le _ _
    _ ≤ ∑ n ∈ I, c * E n + B :=
        add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)) hmain
    _ = c * ∑ n ∈ I, E n + B := by rw [Finset.mul_sum]
    _ ≤ c * D + B := add_le_add (mul_le_mul_of_nonneg_left hE hc) le_rfl

end SN

theorem SS_approx {C₀ : ℝ} (hM : MobiusHyp C₀) : ∃ C y₀ : ℝ, 0 ≤ C ∧ ∀ y ≥ y₀, ∀ ρ : ℝ,
    0 < ρ → ρ * Real.log y ≤ 1 / 100 → ∀ ε α ν β w : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ →
    ‖β‖ ≤ ρ → ‖w‖ ≤ ρ →
    ‖SS y ε α ν β w - SSlead (Real.log y) ε α ν β w‖ ≤ C / Real.log y ^ 2 := by
  obtain ⟨CA, hCA0, hA⟩ := AAn_asymp hM
  obtain ⟨CQ, yQ, hCQ0, hQ⟩ := QQn_asymp hM
  obtain ⟨Cm, ym, hCm0, hm⟩ := main_sum
  obtain ⟨Ce, ye, hCe0, he⟩ := error_sum
  obtain ⟨yp, hp⟩ := norm_psiN_le
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = CA + CQ + 1 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hCAK : CA ≤ K := by rw [hK]; linarith
  have hCQK : CQ ≤ K := by rw [hK]; linarith
  have hKK : 0 ≤ 3 * K + K ^ 2 := by positivity
  refine ⟨(3 * K + K ^ 2) * Ce + Cm, max (max (max yQ ym) (max ye yp)) (Real.exp 1),
    by positivity, ?_⟩
  intro y hy ρ hρ hρy ε α ν β w hε hα hν hβ hw
  simp only [ge_iff_le, max_le_iff] at hy
  obtain ⟨⟨⟨hyQ, hym⟩, ⟨hye, hyp⟩⟩, hyexp⟩ := hy
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hyexp
  have hy2 : 2 ≤ y := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hy1 : 1 ≤ y := by linarith
  have hly : 1 ≤ Real.log y := (Real.le_log_iff_exp_le hy0).mpr hyexp
  have hly0 : 0 < Real.log y := by linarith
  have hlam : ‖ε + w‖ * Real.log y ≤ 1 / 10 := by
    have h1 : ‖ε + w‖ ≤ 7 * ρ := (norm_add_le _ _).trans (by linarith)
    calc ‖ε + w‖ * Real.log y ≤ 7 * ρ * Real.log y := mul_le_mul_of_nonneg_right h1 hly0.le
      _ = 7 * (ρ * Real.log y) := by ring
      _ ≤ 1 / 10 := by linarith
  have hlam1 : ‖ε + w‖ * Real.log y ≤ 1 := by linarith
  have term : ∀ n ∈ Finset.Icc 1 ⌊y⌋₊,
      ‖(μ n : ℂ) ^ 2 * psiN ε α ν β n * AAn y (ε + w) n * QQn y ε α ν β w n
        - (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, tfac ε α ν β p)
          * (AAm (Real.log y) (ε + w) (Real.log (y / n))
              * QQm (Real.log y) ε α ν β w (Real.log (y / n)))‖
      ≤ (3 * K + K ^ 2) * ((μ n : ℝ) ^ 2 * (pprod (fun p => 1 / (p : ℝ)) n / n)
        * ((n : ℝ) / φ n * (errA y n + errQ y ρ n) / Real.log y + errA y n * errQ y ρ n)) := by
    intro n hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    by_cases hsq : Squarefree n
    swap
    · have h0 : μ n = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
      simp [h0]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hny : (n : ℝ) ≤ y := le_trans (by exact_mod_cast hnN) (Nat.floor_le hy0.le)
    have hV : Real.log (y / n) ∈ Set.Icc 0 (Real.log y) := by
      constructor
      · exact Real.log_nonneg ((one_le_div hn0).mpr hny)
      · exact Real.log_le_log (div_pos hy0 hn0) (div_le_self hy0.le (by exact_mod_cast hn1))
    have hφ : (0 : ℝ) < φ n := by exact_mod_cast Nat.totient_pos.mpr hn1
    have hN0 : 0 ≤ (n : ℝ) / φ n := by positivity
    have hNn : ‖((((n : ℝ) / φ n : ℝ) : ℂ))‖ = (n : ℝ) / φ n := by
      rw [Complex.norm_real, Real.norm_of_nonneg hN0]
    have hmn : ‖(μ n : ℂ) ^ 2‖ = (μ n : ℝ) ^ 2 := by
      rw [norm_pow, Complex.norm_intCast, sq_abs]
    have hψ := hp y hyp ρ hρ hρy ε α ν β hε hα hν hβ n hsq hny
    have hEA : 0 ≤ errA y n := SN.errA_nonneg hy1 n
    have hEQ : 0 ≤ errQ y ρ n := hEA.trans (SN.errA_le_errQ hy1 hρ.le n)
    have h1 : ‖AAn y (ε + w) n
        - (((n : ℝ) / φ n : ℝ) : ℂ) * AAm (Real.log y) (ε + w) (Real.log (y / n))‖
        ≤ K * errA y n := by
      calc _ ≤ _ := hA y hy2 (ε + w) hlam n hn1 hny
        _ = CA * errA y n := by unfold errA; ring
        _ ≤ K * errA y n := mul_le_mul_of_nonneg_right hCAK hEA
    have h2 : ‖QQn y ε α ν β w n
        - (((n : ℝ) / φ n : ℝ) : ℂ) * QQm (Real.log y) ε α ν β w (Real.log (y / n))‖
        ≤ K * errQ y ρ n := by
      calc _ ≤ _ := hQ y hyQ ρ hρ hρy ε α ν β w hε hα hν hβ hw n hn1 hny
        _ = CQ * errQ y ρ n := by unfold errQ errA; ring
        _ ≤ K * errQ y ρ n := mul_le_mul_of_nonneg_right hCQK hEQ
    rw [← psiN_mul_sq ε α ν β n]
    exact SN.term_le hmn (sq_nonneg _) hψ hNn hN0 hly0 (norm_AAm_le hly hlam1 hV)
      (norm_QQm_le hly hρ hρy hε hα hν hβ hw hV) hK0 hEA hEQ h1 h2
  rw [SS_diag]
  refine (SN.norm_sum_sub_le (Finset.Icc 1 ⌊y⌋₊)
    (fun n => (μ n : ℂ) ^ 2 * psiN ε α ν β n * AAn y (ε + w) n * QQn y ε α ν β w n)
    (fun n => (((μ n : ℝ) ^ 2 / φ n : ℝ) : ℂ) * (∏ p ∈ n.primeFactors, tfac ε α ν β p)
      * (AAm (Real.log y) (ε + w) (Real.log (y / n))
          * QQm (Real.log y) ε α ν β w (Real.log (y / n))))
    (fun n => (μ n : ℝ) ^ 2 * (pprod (fun p => 1 / (p : ℝ)) n / n)
      * ((n : ℝ) / φ n * (errA y n + errQ y ρ n) / Real.log y + errA y n * errQ y ρ n))
    (SSlead (Real.log y) ε α ν β w) hKK term
    (hm y hym ρ hρ hρy ε α ν β w hε hα hν hβ hw) (he y hye ρ hρ hρy)).trans (le_of_eq ?_)
  ring

end BHB.MTP
end
end Src_BHB_MainTP_SumN

section Src_BHB_MainTP_ZetaNear

open MeasureTheory Complex
open scoped BigOperators Nat Real

noncomputable section

namespace BHB.MTP

open BHB.MT

namespace ZN

theorem norm_add_ge (a b : ℂ) : ‖a‖ - ‖b‖ ≤ ‖a + b‖ := by
  have h := norm_sub_le (a + b) b
  rw [add_sub_cancel_right] at h
  linarith

theorem shift_bounds {ρ : ℝ} {ε α ν β : ℂ} (h4 : 4 * ρ ≤ ‖ε‖) (h6 : ‖ε‖ ≤ 6 * ρ)
    (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ) :
    3 * ρ ≤ ‖ε + α‖ ∧ ‖ε + α‖ ≤ 7 * ρ ∧ 2 * ρ ≤ ‖ε + ν + β‖ ∧ ‖ε + ν + β‖ ≤ 8 * ρ ∧
      3 * ρ ≤ ‖ε + ν‖ ∧ ‖ε + ν‖ ≤ 7 * ρ := by
  have hνβ : ‖ν + β‖ ≤ 2 * ρ := (norm_add_le _ _).trans (by linarith)
  have e : ε + ν + β = ε + (ν + β) := add_assoc _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [norm_add_ge ε α]
  · linarith [norm_add_le ε α]
  · rw [e]; linarith [norm_add_ge ε (ν + β)]
  · rw [e]; linarith [norm_add_le ε (ν + β)]
  · linarith [norm_add_ge ε ν]
  · linarith [norm_add_le ε ν]

theorem ne_zero_of_le_norm {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c) {u : ℂ} (h : c * ρ ≤ ‖u‖) :
    u ≠ 0 := by
  intro h0
  rw [h0, norm_zero] at h
  have := mul_pos hc hρ
  linarith

theorem prod_quot_sub_eq {a1 a2 a3 a4 b1 b2 b3 b4 : ℂ} (h4 : a4 ≠ 0) (hb4 : b4 ≠ 0) :
    a1 * a2 * a3 / a4 - b1 * b2 * b3 / b4
      = ((a1 - b1) * a2 * a3 + b1 * (a2 - b2) * a3 + b1 * b2 * (a3 - b3)) * a4⁻¹
        - (b1 * b2 * b3 / b4) * (a4 - b4) * a4⁻¹ := by
  field_simp
  ring

theorem norm_prod_quot_sub_le {a1 a2 a3 a4 b1 b2 b3 b4 : ℂ} {A E D Z : ℝ}
    (h4 : a4 ≠ 0) (hb4 : b4 ≠ 0)
    (ha2 : ‖a2‖ ≤ A) (ha3 : ‖a3‖ ≤ A) (hb1 : ‖b1‖ ≤ A) (hb2 : ‖b2‖ ≤ A)
    (hE1 : ‖a1 - b1‖ ≤ E) (hE2 : ‖a2 - b2‖ ≤ E) (hE3 : ‖a3 - b3‖ ≤ E) (hE4 : ‖a4 - b4‖ ≤ E)
    (hD : ‖a4‖⁻¹ ≤ D) (hZ : ‖b1 * b2 * b3 / b4‖ ≤ Z) :
    ‖a1 * a2 * a3 / a4 - b1 * b2 * b3 / b4‖ ≤ (3 * E * A ^ 2 + Z * E) * D := by
  have hA : 0 ≤ A := (norm_nonneg _).trans ha2
  have hE : 0 ≤ E := (norm_nonneg _).trans hE1
  have hZ0 : 0 ≤ Z := (norm_nonneg _).trans hZ
  have hD0 : 0 ≤ D := (inv_nonneg.mpr (norm_nonneg _)).trans hD
  rw [prod_quot_sub_eq h4 hb4]
  have hN : ‖(a1 - b1) * a2 * a3 + b1 * (a2 - b2) * a3 + b1 * b2 * (a3 - b3)‖
      ≤ 3 * E * A ^ 2 := by
    calc _ ≤ ‖(a1 - b1) * a2 * a3‖ + ‖b1 * (a2 - b2) * a3‖ + ‖b1 * b2 * (a3 - b3)‖ :=
          norm_add₃_le
      _ = ‖a1 - b1‖ * ‖a2‖ * ‖a3‖ + ‖b1‖ * ‖a2 - b2‖ * ‖a3‖ + ‖b1‖ * ‖b2‖ * ‖a3 - b3‖ := by
          simp only [norm_mul]
      _ ≤ E * A * A + A * E * A + A * A * E := by
          have t1 : ‖a1 - b1‖ * ‖a2‖ * ‖a3‖ ≤ E * A * A :=
            mul_le_mul (mul_le_mul hE1 ha2 (norm_nonneg _) hE) ha3 (norm_nonneg _)
              (mul_nonneg hE hA)
          have t2 : ‖b1‖ * ‖a2 - b2‖ * ‖a3‖ ≤ A * E * A :=
            mul_le_mul (mul_le_mul hb1 hE2 (norm_nonneg _) hA) ha3 (norm_nonneg _)
              (mul_nonneg hA hE)
          have t3 : ‖b1‖ * ‖b2‖ * ‖a3 - b3‖ ≤ A * A * E :=
            mul_le_mul (mul_le_mul hb1 hb2 (norm_nonneg _) hA) hE3 (norm_nonneg _)
              (mul_nonneg hA hA)
          linarith
      _ = 3 * E * A ^ 2 := by ring
  calc _ ≤ ‖((a1 - b1) * a2 * a3 + b1 * (a2 - b2) * a3 + b1 * b2 * (a3 - b3)) * a4⁻¹‖
        + ‖(b1 * b2 * b3 / b4) * (a4 - b4) * a4⁻¹‖ := norm_sub_le _ _
    _ = ‖(a1 - b1) * a2 * a3 + b1 * (a2 - b2) * a3 + b1 * b2 * (a3 - b3)‖ * ‖a4‖⁻¹
        + ‖b1 * b2 * b3 / b4‖ * ‖a4 - b4‖ * ‖a4‖⁻¹ := by
          rw [norm_mul, norm_mul, norm_mul, norm_inv]
    _ ≤ 3 * E * A ^ 2 * D + Z * E * D := by
          have t1 := mul_le_mul hN hD (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
          have t2 := mul_le_mul (mul_le_mul hZ hE4 (norm_nonneg _) hZ0) hD
            (inv_nonneg.mpr (norm_nonneg _)) (mul_nonneg hZ0 hE)
          linarith
    _ = (3 * E * A ^ 2 + Z * E) * D := by ring

theorem norm_diff_le {H X Z Zl S SL κ : ℂ} {a b c d e : ℝ} (hX : ‖X‖ ≤ 2)
    (hH : ‖H - κ‖ ≤ a) (hZ : ‖Z - Zl‖ ≤ b) (hZl : ‖Zl‖ ≤ c) (hS : ‖S - SL‖ ≤ d)
    (hSL : ‖SL‖ ≤ e) :
    ‖H * X * Z * S - κ * (X * (Zl * SL))‖
      ≤ 2 * (a * (c + b) * (e + d) + ‖κ‖ * b * (e + d) + ‖κ‖ * c * d) := by
  have ha : 0 ≤ a := (norm_nonneg _).trans hH
  have hb : 0 ≤ b := (norm_nonneg _).trans hZ
  have hc : 0 ≤ c := (norm_nonneg _).trans hZl
  have hd : 0 ≤ d := (norm_nonneg _).trans hS
  have he : 0 ≤ e := (norm_nonneg _).trans hSL
  have hZn : ‖Z‖ ≤ c + b := by
    have := norm_add_le Zl (Z - Zl)
    rw [add_sub_cancel] at this
    linarith
  have hSn : ‖S‖ ≤ e + d := by
    have := norm_add_le SL (S - SL)
    rw [add_sub_cancel] at this
    linarith
  have eq : H * X * Z * S - κ * (X * (Zl * SL))
      = X * ((H - κ) * Z * S + κ * (Z - Zl) * S + κ * Zl * (S - SL)) := by ring
  rw [eq, norm_mul]
  have h1 : ‖(H - κ) * Z * S‖ ≤ a * (c + b) * (e + d) := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul hH hZn (norm_nonneg _) ha) hSn (norm_nonneg _)
      (mul_nonneg ha (add_nonneg hc hb))
  have h2 : ‖κ * (Z - Zl) * S‖ ≤ ‖κ‖ * b * (e + d) := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hZ (norm_nonneg _)) hSn (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) hb)
  have h3 : ‖κ * Zl * (S - SL)‖ ≤ ‖κ‖ * c * d := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hZl (norm_nonneg _)) hS (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) hc)
  have hsum := norm_add₃_le (a := (H - κ) * Z * S) (b := κ * (Z - Zl) * S)
    (c := κ * Zl * (S - SL))
  have hB : 0 ≤ a * (c + b) * (e + d) + ‖κ‖ * b * (e + d) + ‖κ‖ * c * d := by positivity
  calc ‖X‖ * ‖(H - κ) * Z * S + κ * (Z - Zl) * S + κ * Zl * (S - SL)‖
      ≤ 2 * (a * (c + b) * (e + d) + ‖κ‖ * b * (e + d) + ‖κ‖ * c * d) :=
        mul_le_mul hX (by linarith) (norm_nonneg _) (by norm_num)

theorem real_bound {ρ ly θ A B CS κa : ℝ} (hρ : 0 < ρ) (hly : 1 ≤ ly) (hθ : 0 < θ)
    (hρly : ρ * ly = θ / 50) (hA : 0 ≤ A) (hB : 0 ≤ B) (hCS : 0 ≤ CS) (hκ : 0 ≤ κa) :
    A * (6 * ρ) * (1 / ρ ^ 2 + B / ρ) * (6 / ly + CS / ly ^ 2)
        + κa * (B / ρ) * (6 / ly + CS / ly ^ 2) + κa * (1 / ρ ^ 2) * (CS / ly ^ 2)
      ≤ 6 * A * (6 + CS) * (50 / θ + B) + κa * B * (6 + CS) * (50 / θ)
        + κa * CS * (50 / θ) ^ 2 := by
  have hly0 : 0 < ly := by linarith
  have hed : 6 / ly + CS / ly ^ 2 ≤ (6 + CS) / ly := by
    rw [add_div]
    have : CS / ly ^ 2 ≤ CS / ly :=
      div_le_div_of_nonneg_left hCS hly0 (by nlinarith)
    linarith
  have hρ' : ρ = θ / (50 * ly) := by
    field_simp
    linarith
  have hBly : B / ly ≤ B := div_le_self hB hly
  have hn1 : 0 ≤ A * (6 * ρ) * (1 / ρ ^ 2 + B / ρ) := by
    have : 0 ≤ 1 / ρ ^ 2 + B / ρ := by positivity
    positivity
  have t1 : A * (6 * ρ) * (1 / ρ ^ 2 + B / ρ) * (6 / ly + CS / ly ^ 2)
      ≤ 6 * A * (6 + CS) * (50 / θ + B) := by
    calc _ ≤ A * (6 * ρ) * (1 / ρ ^ 2 + B / ρ) * ((6 + CS) / ly) :=
          mul_le_mul_of_nonneg_left hed hn1
      _ = 6 * A * (6 + CS) * (50 / θ + B / ly) := by
          rw [hρ']
          field_simp
      _ ≤ 6 * A * (6 + CS) * (50 / θ + B) := by
          have : 0 ≤ 6 * A * (6 + CS) := by
            have : 0 ≤ 6 + CS := by linarith
            positivity
          exact mul_le_mul_of_nonneg_left (by linarith) this
  have t2 : κa * (B / ρ) * (6 / ly + CS / ly ^ 2) ≤ κa * B * (6 + CS) * (50 / θ) := by
    calc _ ≤ κa * (B / ρ) * ((6 + CS) / ly) :=
          mul_le_mul_of_nonneg_left hed (by positivity)
      _ = κa * B * (6 + CS) * (50 / θ) := by
          rw [hρ']
          field_simp
  have t3 : κa * (1 / ρ ^ 2) * (CS / ly ^ 2) = κa * CS * (50 / θ) ^ 2 := by
    rw [hρ']
    field_simp
  linarith

theorem one_sub_prime_cpow_ne_zero {p : ℕ} (hp : p.Prime) {u : ℂ} (hu : 0 < u.re) :
    1 - (p : ℂ) ^ (-u) ≠ 0 := by
  intro h
  have h' : (p : ℂ) ^ (-u) = 1 := (sub_eq_zero.mp h).symm
  have hn : ‖(p : ℂ) ^ (-u)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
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

theorem differentiableAt_Thq (q : ℕ) {α ν β s : ℂ} (h3 : 0 < (s + ν).re) :
    DifferentiableAt ℂ (Thq α ν β q) s := by
  unfold Thq
  exact DifferentiableAt.fun_finsetProd
    (fun p hp => differentiableAt_thp (Nat.mem_primeFactors.mp hp).1 h3)

theorem differentiableAt_SS (y : ℝ) {ε α ν β w : ℂ} (h3 : 0 < (1 + ε + ν).re) :
    DifferentiableAt ℂ (fun ε => SS y ε α ν β w) ε := by
  unfold SS
  apply DifferentiableAt.fun_sum
  intro k₁ hk₁
  apply DifferentiableAt.fun_sum
  intro k₂ hk₂
  have hk₁0 : (k₁ : ℂ) ≠ 0 := by
    have := (Finset.mem_Icc.mp hk₁).1
    exact_mod_cast (show k₁ ≠ 0 by omega)
  have hk₂0 : (k₂ : ℂ) ≠ 0 := by
    have := (Finset.mem_Icc.mp hk₂).1
    exact_mod_cast (show k₂ ≠ 0 by omega)
  have d1 : DifferentiableAt ℂ (fun ε : ℂ => (k₁ : ℂ) ^ (-1 - (ε + w))) ε :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl hk₁0)
  have d2 : DifferentiableAt ℂ (fun ε : ℂ => (k₂ : ℂ) ^ (ε + w)) ε :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl hk₂0)
  have h3' : 0 < ((1 + ε) + ν).re := h3
  have d3 : DifferentiableAt ℂ (fun ε : ℂ => Thq α ν β (k₂ / Nat.gcd k₁ k₂) (1 + ε)) ε :=
    DifferentiableAt.comp (g := Thq α ν β (k₂ / Nat.gcd k₁ k₂)) (f := fun ε : ℂ => 1 + ε) ε
      (differentiableAt_Thq _ h3') (by fun_prop)
  exact (differentiableAt_const _).fun_mul ((d1.fun_mul d2).fun_mul d3)

theorem continuous_SSlead_eps (ly : ℝ) (α ν β w : ℂ) :
    Continuous (fun ε : ℂ => SSlead ly ε α ν β w) := by
  have h1 := continuous_SSlead ly
  have h2 : Continuous fun ε : ℂ => (ε, α, ν, β, w) := by fun_prop
  have h3 := h1.comp h2
  have e : ((fun x : ℂ × ℂ × ℂ × ℂ × ℂ => SSlead ly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) ∘
      (fun ε : ℂ => (ε, α, ν, β, w))) = fun ε : ℂ => SSlead ly ε α ν β w := by
    funext ε
    rfl
  rw [e] at h3
  exact h3

end ZN

theorem zeta_one_add_near : ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ u : ℂ, u ≠ 0 → ‖u‖ ≤ δ₀ →
    ‖riemannZeta (1 + u) - 1 / u‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isBigO_riemannZeta_sub_one_div (F := ℂ)).bound
  rw [Metric.eventually_nhds_iff] at hC
  obtain ⟨δ, hδ, h⟩ := hC
  refine ⟨C, δ / 2, by positivity, fun u _ hu => ?_⟩
  have hd : dist (1 + u) 1 < δ := by
    rw [dist_eq_norm, add_sub_cancel_left]
    linarith
  have h' := h hd
  rw [add_sub_cancel_left, norm_one, mul_one] at h'
  exact h'

theorem norm_Zl_le {ρ : ℝ} (hρ : 0 < ρ) {ε α ν β : ℂ} (h4 : 4 * ρ ≤ ‖ε‖) (h6 : ‖ε‖ ≤ 6 * ρ)
    (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ) : ‖Zl ε α ν β‖ ≤ 1 / ρ ^ 2 := by
  obtain ⟨h2a, -, h3a, -, -, h4b⟩ := ZN.shift_bounds h4 h6 hα hν hβ
  have hD : 24 * ρ ^ 3 ≤ ‖ε‖ * ‖ε + α‖ * ‖ε + ν + β‖ := by
    have t := mul_le_mul (mul_le_mul h4 h2a (by positivity) (by positivity)) h3a (by positivity)
      (by positivity)
    nlinarith
  have hD0 : 0 < ‖ε‖ * ‖ε + α‖ * ‖ε + ν + β‖ := by
    have : 0 < 24 * ρ ^ 3 := by positivity
    linarith
  unfold Zl
  rw [norm_div, norm_mul, norm_mul, div_le_iff₀ hD0]
  have e : 1 / ρ ^ 2 * (24 * ρ ^ 3) = 24 * ρ := by
    field_simp
  have : 1 / ρ ^ 2 * (24 * ρ ^ 3) ≤ 1 / ρ ^ 2 * (‖ε‖ * ‖ε + α‖ * ‖ε + ν + β‖) :=
    mul_le_mul_of_nonneg_left hD (by positivity)
  linarith

theorem Zsh_near : ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ₀ → ∀ ε α ν β : ℂ,
    4 * ρ ≤ ‖ε‖ → ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ →
    ‖Zsh α ν β (1 + ε) - Zl ε α ν β‖ ≤ C / ρ := by
  obtain ⟨C₁, δ₁, hδ₁, hz⟩ := zeta_one_add_near
  set E : ℝ := max C₁ 1 with hE
  have hE1 : 1 ≤ E := le_max_right _ _
  have hE0 : 0 < E := by linarith
  refine ⟨64 * E, min (δ₁ / 8) (1 / (16 * E)), lt_min (by positivity) (by positivity), ?_⟩
  intro ρ hρ hρδ ε α ν β h4 h6 hα hν hβ
  have hρ1 : ρ ≤ δ₁ / 8 := hρδ.trans (min_le_left _ _)
  have hρ2 : ρ ≤ 1 / (16 * E) := hρδ.trans (min_le_right _ _)
  have hEle : E ≤ 1 / (16 * ρ) := by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hρ2
    linarith
  obtain ⟨h2a, h2b, h3a, h3b, h4a, h4b⟩ := ZN.shift_bounds h4 h6 hα hν hβ

  have key : ∀ u : ℂ, 2 * ρ ≤ ‖u‖ → ‖u‖ ≤ 8 * ρ →
      u ≠ 0 ∧ ‖riemannZeta (1 + u) - 1 / u‖ ≤ E ∧ ‖1 / u‖ ≤ 1 / (2 * ρ) ∧
        ‖riemannZeta (1 + u)‖ ≤ 1 / ρ := by
    intro u hl hu
    have hu0 : u ≠ 0 := ZN.ne_zero_of_le_norm hρ (by norm_num) hl
    have hzE : ‖riemannZeta (1 + u) - 1 / u‖ ≤ E :=
      (hz u hu0 (by linarith)).trans (le_max_left _ _)
    have hinv : ‖1 / u‖ ≤ 1 / (2 * ρ) := by
      rw [norm_div, norm_one]
      exact one_div_le_one_div_of_le (by positivity) hl
    refine ⟨hu0, hzE, hinv, ?_⟩
    have := norm_add_le (1 / u) (riemannZeta (1 + u) - 1 / u)
    rw [add_sub_cancel] at this
    have e : 1 / (2 * ρ) + 1 / (16 * ρ) ≤ 1 / ρ := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) hρ]
      nlinarith
    linarith
  obtain ⟨n1, z1, i1, a1⟩ := key ε (by linarith) (by linarith)
  obtain ⟨n2, z2, i2, a2⟩ := key (ε + α) (by linarith) (by linarith)
  obtain ⟨n3, z3, i3, a3⟩ := key (ε + ν + β) h3a h3b
  obtain ⟨n4, z4, -, -⟩ := key (ε + ν) (by linarith) (by linarith)

  have hb4 : 1 / (7 * ρ) ≤ ‖1 / (ε + ν)‖ := by
    rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le (by positivity) h4b
  have ha4 : 1 / (16 * ρ) ≤ ‖riemannZeta (1 + (ε + ν))‖ := by
    have := ZN.norm_add_ge (1 / (ε + ν)) (riemannZeta (1 + (ε + ν)) - 1 / (ε + ν))
    rw [add_sub_cancel] at this
    have e : 1 / (16 * ρ) + 1 / (16 * ρ) ≤ 1 / (7 * ρ) := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    linarith
  have ha40 : riemannZeta (1 + (ε + ν)) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at ha4
    have : 0 < 1 / (16 * ρ) := by positivity
    linarith
  have hD : ‖riemannZeta (1 + (ε + ν))‖⁻¹ ≤ 16 * ρ := by
    rw [inv_le_comm₀ (by positivity) (by positivity)]
    rw [one_div] at ha4
    linarith [ha4, show (16 * ρ)⁻¹ = 1 / (16 * ρ) from (one_div _).symm]
  have hb40 : 1 / (ε + ν) ≠ 0 := one_div_ne_zero n4
  have eZ : Zsh α ν β (1 + ε) = riemannZeta (1 + ε) * riemannZeta (1 + (ε + α))
      * riemannZeta (1 + (ε + ν + β)) / riemannZeta (1 + (ε + ν)) := by
    unfold Zsh
    rw [show (1 : ℂ) + ε + α = 1 + (ε + α) by ring, show (1 : ℂ) + ε + ν + β = 1 + (ε + ν + β) by ring,
      show (1 : ℂ) + ε + ν = 1 + (ε + ν) by ring]
  have eZl : Zl ε α ν β = 1 / ε * (1 / (ε + α)) * (1 / (ε + ν + β)) / (1 / (ε + ν)) := by
    unfold Zl
    field_simp
  have hZl := norm_Zl_le hρ h4 h6 hα hν hβ
  rw [eZl] at hZl
  rw [eZ, eZl]
  have hA2 : ‖1 / ε‖ ≤ 1 / ρ := i1.trans (one_div_le_one_div_of_le hρ (by linarith))
  have hA3 : ‖1 / (ε + α)‖ ≤ 1 / ρ := i2.trans (one_div_le_one_div_of_le hρ (by linarith))
  have h := ZN.norm_prod_quot_sub_le ha40 hb40 a2 a3 hA2 hA3 z1 z2 z3 z4 hD hZl
  calc _ ≤ (3 * E * (1 / ρ) ^ 2 + 1 / ρ ^ 2 * E) * (16 * ρ) := h
    _ = 64 * E / ρ := by
        field_simp
        ring

theorem cpow_eq_exp {T : ℝ} (hT : 0 < T) (ε : ℂ) :
    ((T / (2 * π) : ℝ) : ℂ) ^ ε = exp (ε * (L0 T : ℝ)) := by
  have hpos : 0 < T / (2 * π) := by positivity
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hpos.ne'), ← Complex.ofReal_log hpos.le]
  unfold L0
  ring_nf

theorem norm_exp_mul_L0_le {T : ℝ} (hT : 7 ≤ T) {ε : ℂ} (hε : ‖ε‖ ≤ 6 * rhoT T) :
    ‖exp (ε * (L0 T : ℝ))‖ ≤ 2 := by
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  have hL := Real.log_pos hT1
  have hπ : 2 * π < 7 := by have := Real.pi_lt_d2; linarith
  have hπ1 : 1 ≤ 2 * π := by have := Real.pi_gt_three; linarith
  have hL0 : 0 ≤ L0 T := by
    unfold L0
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hL0' : L0 T ≤ Real.log T := by
    unfold L0
    exact Real.log_le_log (by positivity) (div_le_self hT0.le hπ1)
  have hρ0 : 0 ≤ 6 * rhoT T := by
    have := rhoT_pos hT1
    positivity
  rw [Complex.norm_exp]
  have hre : (ε * ((L0 T : ℝ) : ℂ)).re = ε.re * L0 T := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [hre]
  have h1 : ε.re * L0 T ≤ 6 / 50 := by
    calc ε.re * L0 T ≤ ‖ε‖ * L0 T := mul_le_mul_of_nonneg_right (Complex.re_le_norm ε) hL0
      _ ≤ (6 * rhoT T) * Real.log T := mul_le_mul hε hL0' hL0 hρ0
      _ = 6 / 50 := by
          unfold rhoT
          field_simp
  calc Real.exp (ε.re * L0 T) ≤ Real.exp (6 / 50) := Real.exp_le_exp.mpr h1
    _ ≤ 2 := by
      have := Real.log_two_gt_d9
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_le_exp.mpr (by linarith)

theorem continuousOn_JJ_integrand (hRH : RiemannHypothesis) (w : Weight) (θ : ℝ) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ α ν β ww : ℂ, ‖α‖ ≤ rhoT T → ‖ν‖ ≤ rhoT T → ‖β‖ ≤ rhoT T →
      ‖ww‖ ≤ rhoT T →
      ContinuousOn (fun ε => Ht w.h (1 + ε) * ((T / (2 * π) : ℝ) : ℂ) ^ ε * Zsh α ν β (1 + ε)
          * SS (ymol θ T) ε α ν β ww) (sqBdy (4 * rhoT T)) := by
  refine ⟨Real.exp 1, fun T hT α ν β ww hα hν hβ _ => ?_⟩
  have hT1 : 1 < T := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr one_pos) hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hT
  have hρ := rhoT_pos hT1
  have hρ50 : rhoT T ≤ 1 / 50 := by
    have e : rhoT T * Real.log T = 1 / 50 := by
      unfold rhoT
      field_simp
    nlinarith
  intro ε hε
  have h4 : 4 * rhoT T ≤ ‖ε‖ := norm_ge_of_mem_sqBdy hε
  have h6 : ‖ε‖ ≤ 6 * rhoT T := by
    have := norm_le_of_mem_sqBdy hε
    linarith
  obtain ⟨h2a, h2b, h3a, h3b, h4a, h4b⟩ := ZN.shift_bounds h4 h6 hα hν hβ
  have hre : ∀ z : ℂ, ‖z‖ ≤ 7 * rhoT T → 1 / 2 < (1 + z).re := by
    intro z hz
    have := (neg_le_abs z.re).trans (Complex.abs_re_le_norm z)
    rw [Complex.add_re, Complex.one_re]
    linarith
  have n1 : ε ≠ 0 := ZN.ne_zero_of_le_norm hρ (by norm_num : (0 : ℝ) < 4) h4
  have n2 : ε + α ≠ 0 := ZN.ne_zero_of_le_norm hρ (by norm_num : (0 : ℝ) < 3) h2a
  have n3 : ε + ν + β ≠ 0 := ZN.ne_zero_of_le_norm hρ (by norm_num : (0 : ℝ) < 2) h3a
  have n4 : ε + ν ≠ 0 := ZN.ne_zero_of_le_norm hρ (by norm_num : (0 : ℝ) < 3) h4a
  have dz : ∀ g : ℂ → ℂ, DifferentiableAt ℂ g ε → g ε ≠ 1 →
      DifferentiableAt ℂ (fun ε : ℂ => riemannZeta (g ε)) ε := fun g hg hne =>
    DifferentiableAt.comp (g := riemannZeta) (f := g) ε (differentiableAt_riemannZeta hne) hg
  have hz1 : DifferentiableAt ℂ (fun ε : ℂ => riemannZeta (1 + ε)) ε :=
    dz (fun ε => 1 + ε) (by fun_prop) (fun h0 => n1 (by linear_combination h0))
  have hz2 : DifferentiableAt ℂ (fun ε : ℂ => riemannZeta (1 + ε + α)) ε :=
    dz (fun ε => 1 + ε + α) (by fun_prop) (fun h0 => n2 (by linear_combination h0))
  have hz3 : DifferentiableAt ℂ (fun ε : ℂ => riemannZeta (1 + ε + ν + β)) ε :=
    dz (fun ε => 1 + ε + ν + β) (by fun_prop) (fun h0 => n3 (by linear_combination h0))
  have hz4 : DifferentiableAt ℂ (fun ε : ℂ => riemannZeta (1 + ε + ν)) ε :=
    dz (fun ε => 1 + ε + ν) (by fun_prop) (fun h0 => n4 (by linear_combination h0))
  have hre4 : 1 / 2 < (1 + ε + ν).re := by
    rw [add_assoc]
    exact hre _ h4b
  have hz4' : riemannZeta (1 + ε + ν) ≠ 0 := BHB.riemannZeta_ne_zero_of_RH hRH hre4
  have hZ : DifferentiableAt ℂ (fun ε : ℂ => Zsh α ν β (1 + ε)) ε := by
    unfold Zsh
    exact ((hz1.fun_mul hz2).fun_mul hz3).fun_div hz4 hz4'
  have hre1 : 0 < (1 + ε).re := by
    have := hre ε (by linarith)
    linarith
  have hH : DifferentiableAt ℂ (fun ε : ℂ => Ht w.h (1 + ε)) ε :=
    DifferentiableAt.comp (g := Ht w.h) (f := fun ε : ℂ => 1 + ε) ε
      (Ht_differentiableAt w hre1) (by fun_prop)
  have hc0 : ((T / (2 * π) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < T / (2 * π) := by positivity
    exact_mod_cast this.ne'
  have hc : DifferentiableAt ℂ (fun ε : ℂ => ((T / (2 * π) : ℝ) : ℂ) ^ ε) ε :=
    DifferentiableAt.const_cpow differentiableAt_id (Or.inl hc0)
  have hS : DifferentiableAt ℂ (fun ε : ℂ => SS (ymol θ T) ε α ν β ww) ε :=
    ZN.differentiableAt_SS (ymol θ T) (by linarith)
  exact (((hH.fun_mul hc).fun_mul hZ).fun_mul hS).continuousAt.continuousWithinAt

theorem continuousOn_JJlead_integrand (θ : ℝ) {T : ℝ} (hT : 1 < T) {α ν β ww : ℂ}
    (hα : ‖α‖ ≤ rhoT T) (hν : ‖ν‖ ≤ rhoT T) (hβ : ‖β‖ ≤ rhoT T) :
    ContinuousOn (fun ε => exp (ε * (L0 T : ℝ))
        * (Zl ε α ν β * SSlead (Real.log (ymol θ T)) ε α ν β ww)) (sqBdy (4 * rhoT T)) := by
  have hρ := rhoT_pos hT
  have hS : Continuous (fun ε : ℂ => SSlead (Real.log (ymol θ T)) ε α ν β ww) :=
    ZN.continuous_SSlead_eps _ _ _ _ _
  have hZ : ContinuousOn (fun ε : ℂ => Zl ε α ν β) (sqBdy (4 * rhoT T)) := by
    unfold Zl
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro ε hε
    have h4 : 4 * rhoT T ≤ ‖ε‖ := norm_ge_of_mem_sqBdy hε
    have h6 : ‖ε‖ ≤ 6 * rhoT T := by
      have := norm_le_of_mem_sqBdy hε
      linarith
    obtain ⟨h2a, -, h3a, -, -, -⟩ := ZN.shift_bounds h4 h6 hα hν hβ
    have n1 : ε ≠ 0 := ZN.ne_zero_of_le_norm hρ (by norm_num : (0 : ℝ) < 4) h4
    have n2 : ε + α ≠ 0 := ZN.ne_zero_of_le_norm hρ (by norm_num : (0 : ℝ) < 3) h2a
    have n3 : ε + ν + β ≠ 0 := ZN.ne_zero_of_le_norm hρ (by norm_num : (0 : ℝ) < 2) h3a
    exact mul_ne_zero (mul_ne_zero n1 n2) n3
  have hE : Continuous (fun ε : ℂ => exp (ε * (L0 T : ℝ))) := by fun_prop
  exact hE.continuousOn.mul (hZ.mul hS.continuousOn)

theorem integrand_diff_le (hRH : RiemannHypothesis) (w : Weight) {θ : ℝ} (hθ : 0 < θ)
    (hθ' : θ < 1 / 2) : ∃ K T₀ : ℝ, 0 ≤ K ∧ ∀ T ≥ T₀, ∀ α ν β ww : ℂ, ‖α‖ ≤ rhoT T →
      ‖ν‖ ≤ rhoT T → ‖β‖ ≤ rhoT T → ‖ww‖ ≤ rhoT T → ∀ ε ∈ sqBdy (4 * rhoT T),
      ‖Ht w.h (1 + ε) * ((T / (2 * π) : ℝ) : ℂ) ^ ε * Zsh α ν β (1 + ε)
            * SS (ymol θ T) ε α ν β ww
          - (w.kap1 : ℂ) * (exp (ε * (L0 T : ℝ))
            * (Zl ε α ν β * SSlead (Real.log (ymol θ T)) ε α ν β ww))‖ ≤ K := by
  obtain ⟨C₀, hM⟩ := mobiusHyp_of_RH hRH
  obtain ⟨CS, y₀, hCS, hSS⟩ := SS_approx hM
  obtain ⟨CH, hH⟩ := Ht_near w
  obtain ⟨CZ, δZ, hδZ, hZ⟩ := Zsh_near
  have h6CS : 0 ≤ 6 + CS := by linarith
  have hq0 : 0 ≤ 50 / θ := div_nonneg (by norm_num) hθ.le
  refine ⟨2 * (6 * |CH| * (6 + CS) * (50 / θ + |CZ|) + |w.kap1| * |CZ| * (6 + CS) * (50 / θ)
      + |w.kap1| * CS * (50 / θ) ^ 2),
    max 7 (Real.exp (max (max (1 / θ) (|y₀| / θ)) (max (1 / (50 * δZ)) 1))), ?_, ?_⟩
  · have t1 : 0 ≤ 6 * |CH| * (6 + CS) * (50 / θ + |CZ|) :=
      mul_nonneg (mul_nonneg (by positivity) h6CS) (add_nonneg hq0 (abs_nonneg _))
    have t2 : 0 ≤ |w.kap1| * |CZ| * (6 + CS) * (50 / θ) :=
      mul_nonneg (mul_nonneg (by positivity) h6CS) hq0
    have t3 : 0 ≤ |w.kap1| * CS * (50 / θ) ^ 2 :=
      mul_nonneg (mul_nonneg (abs_nonneg _) hCS) (sq_nonneg _)
    linarith
  intro T hT α ν β ww hα hν hβ hww ε hε
  have hT7 : 7 ≤ T := le_trans (le_max_left _ _) hT
  have hTM := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  have hLM := (Real.le_log_iff_exp_le hT0).mpr hTM
  have hL1 : 1 ≤ Real.log T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLM
  have hLθ : 1 / θ ≤ Real.log T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLM
  have hLy : |y₀| / θ ≤ Real.log T :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLM
  have hLδ : 1 / (50 * δZ) ≤ Real.log T :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLM
  have hρ : 0 < rhoT T := rhoT_pos hT1
  have hρL : rhoT T * Real.log T = 1 / 50 := by
    unfold rhoT
    field_simp
  have hρδ : rhoT T ≤ δZ := by
    have h1 : 1 / 50 ≤ δZ * Real.log T := by
      have := mul_le_mul_of_nonneg_left hLδ hδZ.le
      have e : δZ * (1 / (50 * δZ)) = 1 / 50 := by field_simp
      linarith
    nlinarith
  have hρ50 : rhoT T ≤ 1 / 50 := by nlinarith
  have hly : Real.log (ymol θ T) = θ * Real.log T := log_ymol hT0 θ
  have hly1 : 1 ≤ Real.log (ymol θ T) := by
    rw [hly]
    have := mul_le_mul_of_nonneg_left hLθ hθ.le
    have e : θ * (1 / θ) = 1 := by field_simp
    linarith
  have hρly : rhoT T * Real.log (ymol θ T) = θ / 50 := rhoT_mul_log_ymol hT1 θ
  have hρly' : rhoT T * Real.log (ymol θ T) ≤ 1 / 100 := by
    rw [hρly]
    linarith
  have hy : y₀ ≤ ymol θ T := by
    have h1 : |y₀| ≤ Real.log T * θ := by
      have := mul_le_mul_of_nonneg_left hLy hθ.le
      have e : θ * (|y₀| / θ) = |y₀| := by field_simp
      linarith
    have h2 : ymol θ T = Real.exp (Real.log T * θ) := by
      unfold ymol
      exact Real.rpow_def_of_pos hT0 θ
    have h3 := Real.add_one_le_exp (Real.log T * θ)
    have h4 := le_abs_self y₀
    rw [h2]
    linarith
  have h4 : 4 * rhoT T ≤ ‖ε‖ := norm_ge_of_mem_sqBdy hε
  have h6 : ‖ε‖ ≤ 6 * rhoT T := by
    have := norm_le_of_mem_sqBdy hε
    linarith
  have hε2 : ‖ε‖ ≤ 1 / 2 := by linarith
  have bH : ‖Ht w.h (1 + ε) - (w.kap1 : ℂ)‖ ≤ |CH| * (6 * rhoT T) :=
    (hH ε hε2).trans (mul_le_mul (le_abs_self _) h6 (norm_nonneg _) (abs_nonneg _))
  have bZ : ‖Zsh α ν β (1 + ε) - Zl ε α ν β‖ ≤ |CZ| / rhoT T :=
    (hZ (rhoT T) hρ hρδ ε α ν β h4 h6 hα hν hβ).trans
      (div_le_div_of_nonneg_right (le_abs_self _) hρ.le)
  have bZl : ‖Zl ε α ν β‖ ≤ 1 / rhoT T ^ 2 := norm_Zl_le hρ h4 h6 hα hν hβ
  have bS : ‖SS (ymol θ T) ε α ν β ww - SSlead (Real.log (ymol θ T)) ε α ν β ww‖
      ≤ CS / Real.log (ymol θ T) ^ 2 :=
    hSS (ymol θ T) hy (rhoT T) hρ hρly' ε α ν β ww h6 hα hν hβ hww
  have bSL : ‖SSlead (Real.log (ymol θ T)) ε α ν β ww‖ ≤ 6 / Real.log (ymol θ T) :=
    norm_SSlead_le hly1 hρ hρly' h6 hα hν hβ hww
  have bX : ‖exp (ε * (L0 T : ℝ))‖ ≤ 2 := norm_exp_mul_L0_le hT7 h6
  rw [cpow_eq_exp hT0 ε]
  have hmain := ZN.norm_diff_le bX bH bZ bZl bS bSL
  have hreal := ZN.real_bound hρ hly1 hθ hρly (abs_nonneg CH) (abs_nonneg CZ) hCS
    (abs_nonneg w.kap1)
  rw [Complex.norm_real, Real.norm_eq_abs] at hmain
  calc _ ≤ _ := hmain
    _ ≤ _ := by linarith

theorem JJ_approx (hRH : RiemannHypothesis) (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    ∃ C T₀ : ℝ, 0 ≤ C ∧ ∀ T ≥ T₀, ∀ α ν β ww : ℂ, ‖α‖ ≤ rhoT T → ‖ν‖ ≤ rhoT T → ‖β‖ ≤ rhoT T →
      ‖ww‖ ≤ rhoT T →
      ‖JJ w.h θ T α ν β ww - JJlead w.kap1 θ T α ν β ww‖ ≤ C / Real.log T := by
  obtain ⟨K, T₁, hK, hdiff⟩ := integrand_diff_le hRH w hθ hθ'
  obtain ⟨T₂, hcont⟩ := continuousOn_JJ_integrand hRH w θ
  refine ⟨K, max (max T₁ T₂) 2, hK, ?_⟩
  intro T hT α ν β ww hα hν hβ hww
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : (1 : ℝ) < T := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) hT)
  have hL : 0 < Real.log T := Real.log_pos hT3
  have hρ := rhoT_pos hT3
  have hr : (0 : ℝ) ≤ 4 * rhoT T := by positivity
  set f : ℂ → ℂ := fun ε => Ht w.h (1 + ε) * ((T / (2 * π) : ℝ) : ℂ) ^ ε * Zsh α ν β (1 + ε)
    * SS (ymol θ T) ε α ν β ww with hf
  set g : ℂ → ℂ := fun ε => exp (ε * (L0 T : ℝ))
    * (Zl ε α ν β * SSlead (Real.log (ymol θ T)) ε α ν β ww) with hg
  have hfc : ContinuousOn f (sqBdy (4 * rhoT T)) := hcont T hT2 α ν β ww hα hν hβ hww
  have hgc : ContinuousOn g (sqBdy (4 * rhoT T)) := continuousOn_JJlead_integrand θ hT3 hα hν hβ
  have hgc' : ContinuousOn (fun ε => (w.kap1 : ℂ) * g ε) (sqBdy (4 * rhoT T)) :=
    continuousOn_const.mul hgc
  have e : JJ w.h θ T α ν β ww - JJlead w.kap1 θ T α ν β ww
      = (2 * π * I)⁻¹ * sqInt (4 * rhoT T) (fun ε => f ε - (w.kap1 : ℂ) * g ε) := by
    rw [sqInt_sub hr hfc hgc', sqInt_const_mul]
    unfold JJ JJlead
    ring
  rw [e, norm_mul]
  have h2 : ‖(2 * π * I : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    norm_num
  rw [h2]
  have hb : ‖sqInt (4 * rhoT T) (fun ε => f ε - (w.kap1 : ℂ) * g ε)‖ ≤ 8 * (4 * rhoT T) * K :=
    norm_sqInt_le hr fun ε hε => hdiff T hT1 α ν β ww hα hν hβ hww ε hε
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have h3 : (3 : ℝ) < π := Real.pi_gt_three
  calc (2 * π)⁻¹ * ‖sqInt (4 * rhoT T) (fun ε => f ε - (w.kap1 : ℂ) * g ε)‖
      ≤ (2 * π)⁻¹ * (8 * (4 * rhoT T) * K) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hπ.le)
    _ = 16 / (50 * π) * (K / Real.log T) := by
        unfold rhoT
        field_simp
        ring
    _ ≤ 1 * (K / Real.log T) := by
        apply mul_le_mul_of_nonneg_right _ (div_nonneg hK hL.le)
        rw [div_le_one (by positivity)]
        nlinarith
    _ = K / Real.log T := one_mul _

end BHB.MTP
end
end Src_BHB_MainTP_ZetaNear

section Src_BHB_MainTP_LeadBeta

open MeasureTheory Complex
open scoped BigOperators Nat Real

noncomputable section

namespace BHB.MTP

open BHB.MT

def L0c (ly : ℝ) (lam : ℂ) : ℂ :=
  ∫ V in (0 : ℝ)..ly, AAm ly lam V * (((1 / ly : ℝ) : ℂ) * ((dPpoly (V / ly) : ℝ) : ℂ))

def Lfun (ly : ℝ) (lam : ℂ) (D : ℝ → ℂ) : ℂ :=
  ∫ V in (0 : ℝ)..ly, AAm ly lam V *
    (((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * D v)

namespace LR1

theorem continuous_dPpoly : Continuous dPpoly := by
  unfold dPpoly
  fun_prop

theorem continuous_dP_mul (ly V : ℝ) {D : ℝ → ℂ} (hD : Continuous D) :
    Continuous (fun v : ℝ => ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * D v) := by
  have h1 : Continuous (fun v : ℝ => ((dPpoly ((V - v) / ly) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_dPpoly.comp (by fun_prop))
  exact h1.mul hD

theorem continuous_inner (ly : ℝ) {D : ℝ → ℂ} (hD : Continuous D) :
    Continuous (fun V : ℝ => ∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * D v) := by
  have hf : Continuous (Function.uncurry (fun (V : ℝ) (v : ℝ) =>
      ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * D v)) := by
    have h1 : Continuous (fun p : ℝ × ℝ => ((dPpoly ((p.1 - p.2) / ly) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_dPpoly.comp (by fun_prop))
    exact h1.mul (hD.comp continuous_snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf continuous_id

theorem continuous_Lfun_integrand (ly : ℝ) (lam : ℂ) {D : ℝ → ℂ} (hD : Continuous D) :
    Continuous (fun V : ℝ => AAm ly lam V *
      (((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * D v)) :=
  (contDiff_AAm ly lam).continuous.mul (continuous_const.mul (continuous_inner ly hD))

theorem continuous_L0c_integrand (ly : ℝ) (lam : ℂ) :
    Continuous (fun V : ℝ => AAm ly lam V *
      (((1 / ly : ℝ) : ℂ) * ((dPpoly (V / ly) : ℝ) : ℂ))) := by
  refine (contDiff_AAm ly lam).continuous.mul (continuous_const.mul
    (Complex.continuous_ofReal.comp ?_))
  exact continuous_dPpoly.comp (continuous_id.div_const ly)

theorem continuous_DkerA (ε α w : ℂ) : Continuous (DkerA ε α w) := by
  have h1 := continuous_x1 ε w
  have h3 := continuous_x3 α w
  show Continuous (fun v => x1 ε w v + x3 α w v + cv (x1 ε w) (x3 α w) v)
  exact (h1.add h3).add (continuous_cv h1 h3)

theorem continuous_DkerB (ε α ν w : ℂ) : Continuous (DkerB ε α ν w) := by
  have h1 := continuous_x1 ε w
  have h2 := continuous_x2 ν 1 w
  have h3 := continuous_x3 α w
  have h23 := continuous_cv h2 h3
  show Continuous (fun v => x2 ν 1 w v + cv (x1 ε w) (x2 ν 1 w) v + cv (x2 ν 1 w) (x3 α w) v
    + cv (x1 ε w) (cv (x2 ν 1 w) (x3 α w)) v)
  exact (((h2.add (continuous_cv h1 h2)).add h23).add (continuous_cv h1 h23))

theorem cv_x1_exp (ε ν w : ℂ) (hεν : ε + ν ≠ 0) (u : ℝ) :
    cv (x1 ε w) (fun t : ℝ => exp ((w - ν) * t)) u
      = (ε + ν)⁻¹ * (ε * exp ((ε + w) * u) + (-ε) * exp ((w - ν) * u)) := by
  have hAB : ε + w ≠ w - ν := by
    intro h
    apply hεν
    linear_combination h
  have hx1 : x1 ε w = fun t : ℝ => ε * exp ((ε + w) * t) := rfl
  rw [hx1, cv_const_mul_left, cv_exp_exp hAB]
  have e : ε + w - (w - ν) = ε + ν := by ring
  rw [e]
  field_simp
  ring

end LR1

theorem SSlead_eq_Lfun (ly : ℝ) (ε α ν β w : ℂ) :
    SSlead ly ε α ν β w = L0c ly (ε + w) + Lfun ly (ε + w) (Dker ε α ν β w) := by
  have h1 := LR1.continuous_L0c_integrand ly (ε + w)
  have h2 := LR1.continuous_Lfun_integrand ly (ε + w) (continuous_Dker ε α ν β w)
  unfold SSlead L0c Lfun
  rw [← intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun V _ => ?_
  simp only [QQm]
  ring

theorem Lfun_add (ly : ℝ) (lam : ℂ) {D₁ D₂ : ℝ → ℂ} (h1 : Continuous D₁) (h2 : Continuous D₂) :
    Lfun ly lam (fun v => D₁ v + D₂ v) = Lfun ly lam D₁ + Lfun ly lam D₂ := by
  have c1 := LR1.continuous_Lfun_integrand ly lam h1
  have c2 := LR1.continuous_Lfun_integrand ly lam h2
  unfold Lfun
  rw [← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun V _ => ?_
  have hi : (∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * (D₁ v + D₂ v))
      = (∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * D₁ v)
        + ∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * D₂ v := by
    rw [← intervalIntegral.integral_add
      ((LR1.continuous_dP_mul ly V h1).intervalIntegrable _ _)
      ((LR1.continuous_dP_mul ly V h2).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun v _ => ?_
    ring
  simp only
  rw [hi]
  ring

theorem Lfun_const_mul (ly : ℝ) (lam c : ℂ) (D : ℝ → ℂ) :
    Lfun ly lam (fun v => c * D v) = c * Lfun ly lam D := by
  unfold Lfun
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun V _ => ?_
  have hi : (∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * (c * D v))
      = c * ∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * D v := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ => ?_
    ring
  simp only
  rw [hi]
  ring

theorem Lfun_congr {ly : ℝ} (hly : 0 ≤ ly) (lam : ℂ) {D₁ D₂ : ℝ → ℂ}
    (h : ∀ v ∈ Set.Icc 0 ly, D₁ v = D₂ v) : Lfun ly lam D₁ = Lfun ly lam D₂ := by
  unfold Lfun
  refine intervalIntegral.integral_congr fun V hV => ?_
  rw [Set.uIcc_of_le hly] at hV
  have hi : (∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * D₁ v)
      = ∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * D₂ v := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le hV.1] at hv
    rw [h v ⟨hv.1, hv.2.trans hV.2⟩]
  rw [hi]

theorem SSlead_affine (ly : ℝ) (ε α ν β w : ℂ) :
    SSlead ly ε α ν β w
      = (L0c ly (ε + w) + Lfun ly (ε + w) (DkerA ε α w)) + β * Lfun ly (ε + w) (DkerB ε α ν w) := by
  have hD : Dker ε α ν β w = fun v => DkerA ε α w v + β * DkerB ε α ν w v :=
    funext fun v => Dker_affine ε α ν β w v
  have hB : Continuous (fun v => β * DkerB ε α ν w v) :=
    continuous_const.mul (LR1.continuous_DkerB ε α ν w)
  rw [SSlead_eq_Lfun, hD, Lfun_add ly (ε + w) (LR1.continuous_DkerA ε α w) hB, Lfun_const_mul]
  ring

def Yker (α ν w : ℂ) (v : ℝ) : ℂ :=
  x3 α w v - ν * exp ((w - ν) * v) - ν * cv (fun u => exp ((w - ν) * u)) (x3 α w) v

theorem DkerA_sub_DkerB (ε α ν w : ℂ) (hεν : ε + ν ≠ 0) {v : ℝ} (hv : 0 ≤ v) :
    DkerA ε α w v - (ε + ν) * DkerB ε α ν w v = Yker α ν w v := by
  have hx2 : x2 ν 1 w = fun u : ℝ => exp ((w - ν) * u) := by
    funext u
    simp only [x2, one_mul]
  have h1 := continuous_x1 ε w
  have h3 := continuous_x3 α w
  have hEc : Continuous (fun u : ℝ => exp ((w - ν) * u)) := by fun_prop
  have hx1c : Continuous (fun u : ℝ => ε * exp ((ε + w) * u)) := by fun_prop
  have hnegE : Continuous (fun u : ℝ => (-ε) * exp ((w - ν) * u)) := by fun_prop

  have key : cv (x1 ε w) (fun t : ℝ => exp ((w - ν) * t))
      = fun u : ℝ => (ε + ν)⁻¹ * (ε * exp ((ε + w) * u) + (-ε) * exp ((w - ν) * u)) :=
    funext fun u => LR1.cv_x1_exp ε ν w hεν u
  have hx1 : (fun u : ℝ => ε * exp ((ε + w) * u)) = x1 ε w := rfl

  have e1 : cv (x1 ε w) (cv (fun t : ℝ => exp ((w - ν) * t)) (x3 α w)) v
      = (ε + ν)⁻¹ * (cv (x1 ε w) (x3 α w) v
          + (-ε) * cv (fun t : ℝ => exp ((w - ν) * t)) (x3 α w) v) := by
    rw [← cv_assoc h1 hEc h3 hv, key, cv_const_mul_left, cv_add_left hx1c hnegE h3, hx1,
      cv_const_mul_left]
  have alg : ∀ a b c d e s : ℂ, s ≠ 0 →
      a + b + c - s * (d + s⁻¹ * (a + (-ε) * d) + e + s⁻¹ * (c + (-ε) * e))
        = b - (s - ε) * d - (s - ε) * e := by
    intro a b c d e s hs
    field_simp
    ring
  have hfin := alg (ε * exp ((ε + w) * v)) (x3 α w v) (cv (x1 ε w) (x3 α w) v)
    (exp ((w - ν) * v)) (cv (fun t : ℝ => exp ((w - ν) * t)) (x3 α w) v) (ε + ν) hεν
  rw [add_sub_cancel_left] at hfin
  unfold DkerA DkerB Yker
  rw [hx2, e1, congrFun key v]
  exact hfin

def G1 (ly : ℝ) (ε α ν w : ℂ) : ℂ :=
  (L0c ly (ε + w) + Lfun ly (ε + w) (Yker α ν w)) / (ε * (ε + α) * (ε + ν))

theorem cc_one_affine_div {ρ : ℝ} (hρ : 0 < ρ) {e : ℂ} (he : ρ < ‖e‖) (c A B : ℂ) :
    cc ρ 1 (fun β => c * ((A + β * B) / (e + β))) = c * (B / e - A / e ^ 2) := by
  have he0 : e ≠ 0 := by
    intro h
    rw [h, norm_zero] at he
    linarith
  have hne : ∀ z : ℂ, ‖z‖ = ρ → e + z ≠ 0 := by
    intro z hz h
    have h' : e = -z := eq_neg_of_add_eq_zero_left h
    rw [h', norm_neg, hz] at he
    exact lt_irrefl _ he
  have hinv : ContinuousOn (fun z : ℂ => (e + z)⁻¹) (Metric.sphere (0 : ℂ) ρ) := by
    apply ContinuousOn.inv₀ (by fun_prop)
    intro z hz
    exact hne z (by simpa using hz)
  have hc1 : ContinuousOn (fun z : ℂ => A * (e + z)⁻¹) (Metric.sphere (0 : ℂ) ρ) :=
    continuousOn_const.mul hinv
  have hc2 : ContinuousOn (fun z : ℂ => B * (z * (e + z)⁻¹)) (Metric.sphere (0 : ℂ) ρ) :=
    continuousOn_const.mul (continuousOn_id.mul hinv)
  have e1 : (fun β : ℂ => (A + β * B) / (e + β))
      = fun β => A * (e + β)⁻¹ + B * (β * (e + β)⁻¹) := by
    funext β
    rw [div_eq_mul_inv]
    ring
  have e2 : cc ρ 1 (fun z : ℂ => z * (e + z)⁻¹) = cc ρ 0 (fun z : ℂ => (e + z)⁻¹) :=
    cc_succ_mul_id ρ 0 _
  rw [cc_const_mul, e1, cc_add hρ 1 hc1 hc2, cc_const_mul, cc_const_mul, e2,
    cc_inv_add hρ 1 he, cc_inv_add hρ 0 he]
  field_simp
  ring

theorem cc_beta_Glead {ly ρ : ℝ} (hly : 0 < ly) (hρ : 0 < ρ) {ε : ℂ} (hε : 3 * ρ ≤ ‖ε‖)
    {α ν w : ℂ} (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) :
    cc ρ 1 (fun β => Zl ε α ν β * SSlead ly ε α ν β w) = -G1 ly ε α ν w := by
  have hε0 : ε ≠ 0 := by
    intro h
    rw [h, norm_zero] at hε
    linarith
  have hεα : ε + α ≠ 0 := by
    intro h
    have h' : ε = -α := eq_neg_of_add_eq_zero_left h
    rw [h', norm_neg] at hε
    linarith
  have hεν_norm : ρ < ‖ε + ν‖ := by
    have h1 : ‖ε‖ ≤ ‖ε + ν‖ + ‖ν‖ := by
      calc ‖ε‖ = ‖(ε + ν) - ν‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖ε + ν‖ + ‖ν‖ := norm_sub_le _ _
    linarith
  have hεν : ε + ν ≠ 0 := by
    intro h
    rw [h, norm_zero] at hεν_norm
    linarith
  obtain ⟨A, hA⟩ : ∃ A : ℂ, A = L0c ly (ε + w) + Lfun ly (ε + w) (DkerA ε α w) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℂ, B = Lfun ly (ε + w) (DkerB ε α ν w) := ⟨_, rfl⟩
  have e1 : (fun β => Zl ε α ν β * SSlead ly ε α ν β w)
      = fun β => ((ε + ν) / (ε * (ε + α))) * ((A + β * B) / (ε + ν + β)) := by
    funext β
    rw [SSlead_affine, ← hA, ← hB]
    unfold Zl
    simp only [div_eq_mul_inv, mul_inv]
    ring

  have e2 : A - (ε + ν) * B = L0c ly (ε + w) + Lfun ly (ε + w) (Yker α ν w) := by
    have hBc : Continuous (fun v => (-(ε + ν)) * DkerB ε α ν w v) :=
      continuous_const.mul (LR1.continuous_DkerB ε α ν w)
    have h := Lfun_add ly (ε + w) (LR1.continuous_DkerA ε α w) hBc
    rw [Lfun_const_mul] at h
    have h2 : Lfun ly (ε + w) (fun v => DkerA ε α w v + -(ε + ν) * DkerB ε α ν w v)
        = Lfun ly (ε + w) (Yker α ν w) :=
      Lfun_congr hly.le (ε + w) fun v hv => by
        rw [← DkerA_sub_DkerB ε α ν w hεν hv.1]
        ring
    rw [← h2, h, hA, hB]
    ring
  rw [e1, cc_one_affine_div hρ hεν_norm]
  unfold G1
  rw [← e2]
  field_simp
  ring

end BHB.MTP
end
end Src_BHB_MainTP_LeadBeta

section Src_BHB_MainTP_LeadDD

open MeasureTheory Complex
open scoped BigOperators Nat Real

noncomputable section

namespace BHB.MTP

open BHB.MT

namespace LR2

def SPpoly (x : ℝ) : ℝ := (3 * x ^ 3 - 3 * x ^ 4 / 2 + x ^ 5 / 5) / 4

theorem hasDerivAt_SPpoly (x : ℝ) : HasDerivAt SPpoly (Ppoly x ^ 2) x := by
  have h : HasDerivAt (fun x : ℝ => (3 * x ^ 3 - 3 * x ^ 4 / 2 + x ^ 5 / 5) / 4)
      ((3 * ((3 : ℕ) * x ^ (3 - 1) * 1) - 3 * ((4 : ℕ) * x ^ (4 - 1) * 1) / 2
        + (5 : ℕ) * x ^ (5 - 1) * 1 / 5) / 4) x :=
    (((((hasDerivAt_id' x).pow 3).const_mul 3).sub
      ((((hasDerivAt_id' x).pow 4).const_mul 3).div_const 2)).add
      (((hasDerivAt_id' x).pow 5).div_const 5)).div_const 4
  have e : SPpoly = fun x : ℝ => (3 * x ^ 3 - 3 * x ^ 4 / 2 + x ^ 5 / 5) / 4 := rfl
  rw [e]
  convert h using 1
  unfold Ppoly
  norm_num
  ring

theorem SPpoly_zero : SPpoly 0 = 0 := by unfold SPpoly; norm_num

theorem SPpoly_one : SPpoly 1 = 17 / 40 := by unfold SPpoly; norm_num

theorem hasDerivAt_comp_div {f : ℝ → ℝ} {f' : ℝ} (ly V : ℝ) (hf : HasDerivAt f f' (V / ly)) :
    HasDerivAt (fun V => f (V / ly)) (f' / ly) V :=
  (hf.comp V ((hasDerivAt_id' V).div_const ly)).congr_deriv (by ring)

theorem hasDerivAt_comp_sub_div {f : ℝ → ℝ} {f' : ℝ} (ly V v : ℝ)
    (hf : HasDerivAt f f' ((V - v) / ly)) :
    HasDerivAt (fun v => f ((V - v) / ly)) (-f' / ly) v :=
  (hf.comp v (((hasDerivAt_id' v).const_sub V).div_const ly)).congr_deriv (by ring)

theorem integral_ofReal_eq {a b : ℝ} {F f : ℝ → ℝ} (h : ∀ x, HasDerivAt F (f x) x)
    (c : Continuous f) : ∫ x in a..b, ((f x : ℝ) : ℂ) = ((F b - F a : ℝ) : ℂ) := by
  rw [intervalIntegral.integral_ofReal,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x) (c.intervalIntegrable a b)]

theorem integral_ofReal_add_mul {a b : ℝ} (lam : ℂ) {F₁ F₂ f₁ f₂ : ℝ → ℝ}
    (h₁ : ∀ x, HasDerivAt F₁ (f₁ x) x) (h₂ : ∀ x, HasDerivAt F₂ (f₂ x) x)
    (c₁ : Continuous f₁) (c₂ : Continuous f₂) :
    ∫ x in a..b, (((f₁ x : ℝ) : ℂ) + lam * ((f₂ x : ℝ) : ℂ))
      = ((F₁ b - F₁ a : ℝ) : ℂ) + lam * ((F₂ b - F₂ a : ℝ) : ℂ) := by
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun x => ((F₁ x : ℝ) : ℂ) + lam * ((F₂ x : ℝ) : ℂ))
      (((f₁ x : ℝ) : ℂ) + lam * ((f₂ x : ℝ) : ℂ)) x :=
    fun x _ => (h₁ x).ofReal_comp.add ((h₂ x).ofReal_comp.const_mul lam)
  have hc : Continuous (fun x => ((f₁ x : ℝ) : ℂ) + lam * ((f₂ x : ℝ) : ℂ)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable a b)]
  push_cast
  ring

theorem inner_one {ly : ℝ} (hly : ly ≠ 0) (V : ℝ) :
    (∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * 1)
      = ((ly * Ppoly (V / ly) : ℝ) : ℂ) := by
  simp only [mul_one]
  rw [integral_ofReal_eq (F := fun v => -ly * Ppoly ((V - v) / ly))
    (f := fun v => dPpoly ((V - v) / ly))
    (fun v => ((hasDerivAt_comp_sub_div ly V v (hasDerivAt_Ppoly _)).const_mul (-ly)).congr_deriv
      (by field_simp))
    (by unfold dPpoly; fun_prop)]
  congr 1
  rw [sub_self, sub_zero, zero_div, Ppoly_zero]
  ring

theorem inner_id {ly : ℝ} (hly : ly ≠ 0) (V : ℝ) :
    (∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * (v : ℂ))
      = ((ly ^ 2 * PPpoly (V / ly) : ℝ) : ℂ) := by
  simp only [← Complex.ofReal_mul]
  have hd : ∀ v : ℝ, HasDerivAt
      (fun v => -ly * v * Ppoly ((V - v) / ly) - ly ^ 2 * PPpoly ((V - v) / ly))
      (dPpoly ((V - v) / ly) * v) v := by
    intro v
    have h1 := ((hasDerivAt_id' v).const_mul (-ly)).mul
      (hasDerivAt_comp_sub_div ly V v (hasDerivAt_Ppoly ((V - v) / ly)))
    have h2 := (hasDerivAt_comp_sub_div ly V v (hasDerivAt_PPpoly ((V - v) / ly))).const_mul (ly ^ 2)
    refine (h1.sub h2).congr_deriv ?_
    field_simp
    ring
  rw [integral_ofReal_eq hd (by unfold dPpoly; fun_prop)]
  congr 1
  rw [sub_self, sub_zero, zero_div, Ppoly_zero, PPpoly_zero]
  ring

theorem Lfun_smul (ly : ℝ) (lam c : ℂ) (D : ℝ → ℂ) :
    Lfun ly lam (fun v => c * D v) = c * Lfun ly lam D := by
  unfold Lfun
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun V _ => ?_
  have hi : (∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * (c * D v))
      = c * ∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * D v := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ => ?_
    ring
  simp only
  rw [hi]
  ring

theorem Lfun_congr' {ly : ℝ} (hly : 0 ≤ ly) (lam : ℂ) {D₁ D₂ : ℝ → ℂ}
    (h : ∀ v ∈ Set.Icc 0 ly, D₁ v = D₂ v) : Lfun ly lam D₁ = Lfun ly lam D₂ := by
  unfold Lfun
  refine intervalIntegral.integral_congr fun V hV => ?_
  rw [Set.uIcc_of_le hly] at hV
  have hi : (∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * D₁ v)
      = ∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * D₂ v := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le hV.1] at hv
    rw [h v ⟨hv.1, hv.2.trans hV.2⟩]
  rw [hi]

theorem ne_zero_of_lt_norm {ρ : ℝ} (hρ : 0 ≤ ρ) {e : ℂ} (he : ρ < ‖e‖) : e ≠ 0 := by
  intro h
  rw [h, norm_zero] at he
  linarith

theorem add_ne_zero_of_norm_le {ρ : ℝ} {e : ℂ} (he : ρ < ‖e‖) {z : ℂ} (hz : ‖z‖ ≤ ρ) :
    e + z ≠ 0 := by
  intro h
  have h' : e = -z := eq_neg_of_add_eq_zero_left h
  rw [h', norm_neg] at he
  linarith

theorem continuousOn_inv_add {ρ : ℝ} {e : ℂ} (he : ρ < ‖e‖) :
    ContinuousOn (fun z : ℂ => (e + z)⁻¹) (Metric.sphere (0 : ℂ) ρ) := by
  have h1 : ContinuousOn (fun z : ℂ => e + z) (Metric.sphere (0 : ℂ) ρ) := by fun_prop
  refine h1.inv₀ fun z hz => ?_
  have hz' : ‖z‖ = ρ := by simpa using hz
  exact add_ne_zero_of_norm_le he hz'.le

theorem cc_one_affine {ρ : ℝ} (hρ : 0 < ρ) {e : ℂ} (he : ρ < ‖e‖) (c A B : ℂ) :
    cc ρ 1 (fun β => c * ((A + β * B) / (e + β))) = c * (B / e - A / e ^ 2) := by
  have he0 : e ≠ 0 := ne_zero_of_lt_norm hρ.le he
  have hinv := continuousOn_inv_add he
  have hc1 : ContinuousOn (fun z : ℂ => A * (e + z)⁻¹) (Metric.sphere (0 : ℂ) ρ) :=
    continuousOn_const.mul hinv
  have hc2 : ContinuousOn (fun z : ℂ => B * (z * (e + z)⁻¹)) (Metric.sphere (0 : ℂ) ρ) :=
    continuousOn_const.mul (continuousOn_id.mul hinv)
  have e1 : (fun β : ℂ => (A + β * B) / (e + β))
      = fun β => A * (e + β)⁻¹ + B * (β * (e + β)⁻¹) := by
    funext β
    rw [div_eq_mul_inv]
    ring
  have e2 : cc ρ 1 (fun z : ℂ => z * (e + z)⁻¹) = cc ρ 0 (fun z : ℂ => (e + z)⁻¹) :=
    cc_succ_mul_id ρ 0 _
  rw [cc_const_mul, e1, cc_add hρ 1 hc1 hc2, cc_const_mul, cc_const_mul, e2,
    cc_inv_add hρ 1 he, cc_inv_add hρ 0 he]
  field_simp
  ring

theorem cc_one_quad {ρ : ℝ} (hρ : 0 < ρ) (c₀ c₁ c₂ : ℂ) :
    cc ρ 1 (fun w => c₀ + w * (c₁ + w * c₂)) = c₁ := by
  have e2 : cc ρ 1 (fun w : ℂ => w * (c₁ + w * c₂)) = cc ρ 0 (fun w : ℂ => c₁ + w * c₂) :=
    cc_succ_mul_id ρ 0 _
  have hc : ContinuousOn (fun w : ℂ => w * (c₁ + w * c₂)) (Metric.sphere (0 : ℂ) ρ) := by
    fun_prop
  rw [cc_add hρ 1 continuousOn_const hc, cc_const hρ, e2,
    cc_zero_eq hρ (by fun_prop : Differentiable ℂ fun w : ℂ => c₁ + w * c₂).differentiableOn]
  simp

theorem hasDerivAt_integral_param {f f' : ℂ → ℝ → ℂ}
    (hf : Continuous (Function.uncurry f)) (hf' : Continuous (Function.uncurry f'))
    (hd : ∀ z t, HasDerivAt (fun z => f z t) (f' z t) z) (a b : ℝ) (z₀ : ℂ) :
    HasDerivAt (fun z => ∫ t in a..b, f z t) (∫ t in a..b, f' z₀ t) z₀ := by
  have hK : IsCompact (Metric.closedBall z₀ 1 ×ˢ Set.uIcc a b) :=
    (isCompact_closedBall z₀ 1).prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf'.continuousOn
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C)
    (Metric.closedBall_mem_nhds z₀ one_pos)
    (Filter.Eventually.of_forall fun z => (hf.uncurry_left z).aestronglyMeasurable)
    ((hf.uncurry_left z₀).intervalIntegrable a b)
    ((hf'.uncurry_left z₀).aestronglyMeasurable)
    (ae_of_all _ fun t ht z hz => hC (z, t) ⟨hz, Set.uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const
    (ae_of_all _ fun t _ z _ => hd z t)).2

end LR2

theorem L0c_eq {ly : ℝ} (hly : 0 < ly) (lam : ℂ) : L0c ly lam = (13 / 12 : ℂ) / ly + lam / 2 := by
  have hly0 : ly ≠ 0 := hly.ne'
  have e : L0c ly lam = ∫ V in (0 : ℝ)..ly,
      (((dPpoly (V / ly) ^ 2 / ly ^ 2 : ℝ) : ℂ)
        + lam * ((Ppoly (V / ly) * dPpoly (V / ly) / ly : ℝ) : ℂ)) := by
    unfold L0c
    refine intervalIntegral.integral_congr fun V _ => ?_
    simp only [AAm]
    push_cast
    ring
  have h₁ : ∀ V : ℝ, HasDerivAt (fun V => -dPpoly (V / ly) ^ 3 / (3 * ly))
      (dPpoly (V / ly) ^ 2 / ly ^ 2) V := by
    intro V
    refine (((LR2.hasDerivAt_comp_div ly V (hasDerivAt_dPpoly (V / ly))).pow 3).neg.div_const
      (3 * ly)).congr_deriv ?_
    norm_num
    field_simp
  have h₂ : ∀ V : ℝ, HasDerivAt (fun V => Ppoly (V / ly) ^ 2 / 2)
      (Ppoly (V / ly) * dPpoly (V / ly) / ly) V := by
    intro V
    refine (((LR2.hasDerivAt_comp_div ly V (hasDerivAt_Ppoly (V / ly))).pow 2).div_const
      2).congr_deriv ?_
    norm_num
    ring
  rw [e, LR2.integral_ofReal_add_mul lam h₁ h₂ (by unfold dPpoly; fun_prop)
    (by unfold Ppoly dPpoly; fun_prop)]
  rw [div_self hly0, zero_div, Ppoly_one, Ppoly_zero]
  unfold dPpoly
  push_cast
  field_simp
  ring

theorem Lfun_one {ly : ℝ} (hly : 0 < ly) (lam : ℂ) :
    Lfun ly lam (fun _ => 1) = 1 / 2 + lam * ly * (17 / 40 : ℂ) := by
  have hly0 : ly ≠ 0 := hly.ne'
  have hlyc : (ly : ℂ) ≠ 0 := by exact_mod_cast hly0
  have e : Lfun ly lam (fun _ => 1) = ∫ V in (0 : ℝ)..ly,
      (((dPpoly (V / ly) * Ppoly (V / ly) / ly : ℝ) : ℂ)
        + lam * ((Ppoly (V / ly) ^ 2 : ℝ) : ℂ)) := by
    unfold Lfun
    refine intervalIntegral.integral_congr fun V _ => ?_
    simp only
    rw [LR2.inner_one hly0 V]
    simp only [AAm]
    push_cast
    field_simp
  have h₁ : ∀ V : ℝ, HasDerivAt (fun V => Ppoly (V / ly) ^ 2 / 2)
      (dPpoly (V / ly) * Ppoly (V / ly) / ly) V := by
    intro V
    refine (((LR2.hasDerivAt_comp_div ly V (hasDerivAt_Ppoly (V / ly))).pow 2).div_const
      2).congr_deriv ?_
    norm_num
    ring
  have h₂ : ∀ V : ℝ, HasDerivAt (fun V => ly * LR2.SPpoly (V / ly)) (Ppoly (V / ly) ^ 2) V := by
    intro V
    refine ((LR2.hasDerivAt_comp_div ly V (LR2.hasDerivAt_SPpoly (V / ly))).const_mul
      ly).congr_deriv ?_
    field_simp
  rw [e, LR2.integral_ofReal_add_mul lam h₁ h₂ (by unfold Ppoly dPpoly; fun_prop)
    (by unfold Ppoly; fun_prop)]
  rw [div_self hly0, zero_div, Ppoly_one, Ppoly_zero, LR2.SPpoly_one, LR2.SPpoly_zero]
  push_cast
  ring

theorem Lfun_id {ly : ℝ} (hly : 0 < ly) (lam : ℂ) :
    Lfun ly lam (fun v => (v : ℂ)) = ly * (19 / 120 : ℂ) + lam * ly ^ 2 * (49 / 288 : ℂ) := by
  have hly0 : ly ≠ 0 := hly.ne'
  have hlyc : (ly : ℂ) ≠ 0 := by exact_mod_cast hly0
  have e : Lfun ly lam (fun v => (v : ℂ)) = ∫ V in (0 : ℝ)..ly,
      (((dPpoly (V / ly) * PPpoly (V / ly) : ℝ) : ℂ)
        + lam * ((ly * Ppoly (V / ly) * PPpoly (V / ly) : ℝ) : ℂ)) := by
    unfold Lfun
    refine intervalIntegral.integral_congr fun V _ => ?_
    simp only
    rw [LR2.inner_id hly0 V]
    simp only [AAm]
    push_cast
    field_simp
  have h₁ : ∀ V : ℝ, HasDerivAt
      (fun V => ly * (Ppoly (V / ly) * PPpoly (V / ly) - LR2.SPpoly (V / ly)))
      (dPpoly (V / ly) * PPpoly (V / ly)) V := by
    intro V
    refine ((((LR2.hasDerivAt_comp_div ly V (hasDerivAt_Ppoly (V / ly))).mul
      (LR2.hasDerivAt_comp_div ly V (hasDerivAt_PPpoly (V / ly)))).sub
      (LR2.hasDerivAt_comp_div ly V (LR2.hasDerivAt_SPpoly (V / ly)))).const_mul ly).congr_deriv ?_
    field_simp
    ring
  have h₂ : ∀ V : ℝ, HasDerivAt (fun V => ly ^ 2 * PPpoly (V / ly) ^ 2 / 2)
      (ly * Ppoly (V / ly) * PPpoly (V / ly)) V := by
    intro V
    refine ((((LR2.hasDerivAt_comp_div ly V (hasDerivAt_PPpoly (V / ly))).pow 2).const_mul
      (ly ^ 2)).div_const 2).congr_deriv ?_
    norm_num
    field_simp
  rw [e, LR2.integral_ofReal_add_mul lam h₁ h₂ (by unfold PPpoly dPpoly; fun_prop)
    (by unfold Ppoly PPpoly; fun_prop)]
  rw [div_self hly0, zero_div, Ppoly_one, Ppoly_zero, PPpoly_one, PPpoly_zero, LR2.SPpoly_one,
    LR2.SPpoly_zero]
  push_cast
  ring

theorem Yker_nu_zero (α w : ℂ) (v : ℝ) : Yker α 0 w v = α - w := by
  unfold Yker x3
  simp

namespace LR2

theorem mul_integral_exp (ν c : ℂ) (v : ℝ) :
    ν * (∫ u in (0 : ℝ)..v, exp (-ν * u) * c) = c * (1 - exp (-ν * v)) := by
  rw [← intervalIntegral.integral_const_mul]
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) v,
      HasDerivAt (fun u : ℝ => -c * exp (-ν * u)) (ν * (exp (-ν * u) * c)) u := by
    intro u _
    have h1 : HasDerivAt (fun u : ℝ => -ν * (u : ℂ)) (-ν * ((1 : ℝ) : ℂ)) u :=
      ((hasDerivAt_id' u).ofReal_comp).const_mul (-ν)
    exact (h1.cexp.const_mul (-c)).congr_deriv (by push_cast; ring)
  have hc : Continuous (fun u : ℝ => ν * (exp (-ν * u) * c)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 v)]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  ring

end LR2

theorem Yker_w_zero (α ν : ℂ) {v : ℝ} (hv : 0 ≤ v) :
    Yker α ν 0 v = (α - ν) * exp (-ν * v) := by

  have _ := hv
  have h := LR2.mul_integral_exp ν α v
  unfold Yker cv x3
  simp only [zero_sub, sub_zero]
  rw [h]
  ring

theorem G1_nu_zero {ly : ℝ} (hly : 0 < ly) (ε α w : ℂ) :
    G1 ly ε α 0 w
      = ((13 / 12 : ℂ) / ly + (ε + w) / 2 + (α - w) * (1 / 2 + (ε + w) * ly * (17 / 40 : ℂ)))
          / (ε * (ε + α) * ε) := by
  have hY : Yker α 0 w = fun _ => (α - w) * 1 :=
    funext fun v => by rw [Yker_nu_zero]; ring
  unfold G1
  rw [hY, LR2.Lfun_smul, Lfun_one hly, L0c_eq hly, add_zero]

def PhiN (ly : ℝ) (ε ν : ℂ) : ℂ := Lfun ly ε (fun v => exp (-ν * v))

theorem G1_w_zero {ly : ℝ} (hly : 0 < ly) (ε α ν : ℂ) :
    G1 ly ε α ν 0
      = ((13 / 12 : ℂ) / ly + ε / 2 + (α - ν) * PhiN ly ε ν) / (ε * (ε + α) * (ε + ν)) := by
  have hY : Lfun ly (ε + 0) (Yker α ν 0) = (α - ν) * PhiN ly ε ν := by
    rw [LR2.Lfun_congr' hly.le (ε + 0) (D₂ := fun v => (α - ν) * exp (-ν * v))
      (fun v hv => Yker_w_zero α ν hv.1), LR2.Lfun_smul, add_zero]
    rfl
  unfold G1
  rw [hY, L0c_eq hly, add_zero]

namespace LR2

theorem continuous_dP_param (ly : ℝ) :
    Continuous (fun p : (ℂ × ℝ) × ℝ =>
      ((dPpoly ((p.1.2 - p.2) / ly) : ℝ) : ℂ) * exp (-p.1.1 * p.2)) := by
  unfold dPpoly
  fun_prop

theorem continuous_dP_param' (ly : ℝ) :
    Continuous (fun p : (ℂ × ℝ) × ℝ =>
      ((dPpoly ((p.1.2 - p.2) / ly) : ℝ) : ℂ) * (-(p.2 : ℂ) * exp (-p.1.1 * p.2))) := by
  unfold dPpoly
  fun_prop

theorem continuous_AAm' (ly : ℝ) (lam : ℂ) : Continuous (AAm ly lam) := by
  unfold AAm Ppoly dPpoly
  fun_prop

theorem hasDerivAt_inner (ly V : ℝ) (z : ℂ) :
    HasDerivAt (fun z : ℂ => ∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * exp (-z * v))
      (∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * (-(v : ℂ) * exp (-z * v))) z := by
  refine hasDerivAt_integral_param
    (f := fun z v => ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * exp (-z * v))
    (f' := fun z v => ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * (-(v : ℂ) * exp (-z * v)))
    ?_ ?_ ?_ 0 V z
  · show Continuous (fun p : ℂ × ℝ => ((dPpoly ((V - p.2) / ly) : ℝ) : ℂ) * exp (-p.1 * p.2))
    unfold dPpoly
    fun_prop
  · show Continuous (fun p : ℂ × ℝ =>
      ((dPpoly ((V - p.2) / ly) : ℝ) : ℂ) * (-(p.2 : ℂ) * exp (-p.1 * p.2)))
    unfold dPpoly
    fun_prop
  · intro z v
    have h1 : HasDerivAt (fun z : ℂ => -z * (v : ℂ)) (-1 * (v : ℂ)) z :=
      ((hasDerivAt_id' z).neg).mul_const (v : ℂ)
    have h := (h1.cexp).const_mul (((dPpoly ((V - v) / ly) : ℝ) : ℂ))
    exact h.congr_deriv (by ring)

theorem hasDerivAt_PhiN (ly : ℝ) (ε z : ℂ) :
    HasDerivAt (PhiN ly ε) (∫ V in (0 : ℝ)..ly, AAm ly ε V * (((1 / ly : ℝ) : ℂ) *
      ∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * (-(v : ℂ) * exp (-z * v)))) z := by
  have hJ : Continuous (fun p : ℂ × ℝ =>
      ∫ v in (0 : ℝ)..p.2, ((dPpoly ((p.2 - v) / ly) : ℝ) : ℂ) * exp (-p.1 * v)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℂ × ℝ) (v : ℝ) => ((dPpoly ((p.2 - v) / ly) : ℝ) : ℂ) * exp (-p.1 * v))
      (continuous_dP_param ly) continuous_snd
  have hJ' : Continuous (fun p : ℂ × ℝ =>
      ∫ v in (0 : ℝ)..p.2, ((dPpoly ((p.2 - v) / ly) : ℝ) : ℂ) * (-(v : ℂ) * exp (-p.1 * v))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℂ × ℝ) (v : ℝ) =>
        ((dPpoly ((p.2 - v) / ly) : ℝ) : ℂ) * (-(v : ℂ) * exp (-p.1 * v)))
      (continuous_dP_param' ly) continuous_snd
  have e : PhiN ly ε = fun z => ∫ V in (0 : ℝ)..ly, AAm ly ε V * (((1 / ly : ℝ) : ℂ) *
      ∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * exp (-z * v)) := rfl
  rw [e]
  refine hasDerivAt_integral_param
    (f := fun z V => AAm ly ε V * (((1 / ly : ℝ) : ℂ) *
      ∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * exp (-z * v)))
    (f' := fun z V => AAm ly ε V * (((1 / ly : ℝ) : ℂ) *
      ∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * (-(v : ℂ) * exp (-z * v))))
    ?_ ?_ ?_ 0 ly z
  · exact ((continuous_AAm' ly ε).comp continuous_snd).mul (continuous_const.mul hJ)
  · exact ((continuous_AAm' ly ε).comp continuous_snd).mul (continuous_const.mul hJ')
  · intro z V
    exact ((hasDerivAt_inner ly V z).const_mul _).const_mul _

end LR2

theorem differentiable_PhiN (ly : ℝ) (ε : ℂ) : Differentiable ℂ (PhiN ly ε) :=
  fun z => (LR2.hasDerivAt_PhiN ly ε z).differentiableAt

theorem PhiN_zero {ly : ℝ} (hly : 0 < ly) (ε : ℂ) :
    PhiN ly ε 0 = 1 / 2 + ε * ly * (17 / 40 : ℂ) := by
  have e : PhiN ly ε 0 = Lfun ly ε (fun _ => 1) := by
    unfold PhiN
    congr 1
    funext v
    simp
  rw [e, Lfun_one hly]

theorem deriv_PhiN_zero {ly : ℝ} (hly : 0 < ly) (ε : ℂ) :
    deriv (PhiN ly ε) 0 = -(ly * (19 / 120 : ℂ) + ε * ly ^ 2 * (49 / 288 : ℂ)) := by
  rw [(LR2.hasDerivAt_PhiN ly ε 0).deriv]
  have e : (∫ V in (0 : ℝ)..ly, AAm ly ε V * (((1 / ly : ℝ) : ℂ) *
      ∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * (-(v : ℂ) * exp (-0 * v))))
      = Lfun ly ε (fun v => (-1) * (v : ℂ)) := by
    unfold Lfun
    have h : ∀ v : ℝ, -(v : ℂ) * exp (-0 * v) = (-1) * (v : ℂ) := by
      intro v
      simp
    simp only [h]
  rw [e, LR2.Lfun_smul, Lfun_id hly]
  ring

theorem cc_two_slice {ρ : ℝ} (hρ : 0 < ρ) {ε : ℂ} (hε : ρ < ‖ε‖) (b₀ b₁ : ℂ) :
    cc ρ 2 (fun α => (b₀ + α * b₁) / (ε * (ε + α) * ε)) = (b₀ / ε ^ 2 - b₁ / ε) / ε ^ 3 := by
  have hε0 : ε ≠ 0 := LR2.ne_zero_of_lt_norm hρ.le hε
  have hinv := LR2.continuousOn_inv_add hε
  have e : cc ρ 2 (fun α => (b₀ + α * b₁) / (ε * (ε + α) * ε))
      = cc ρ 2 (fun α => b₁ / ε ^ 2 + (b₀ - ε * b₁) / ε ^ 2 * (ε + α)⁻¹) := by
    refine cc_congr hρ.le 2 fun z hz => ?_
    have h1 := LR2.add_ne_zero_of_norm_le hε hz.le
    field_simp
    ring
  have hc : ContinuousOn (fun z : ℂ => (b₀ - ε * b₁) / ε ^ 2 * (ε + z)⁻¹)
      (Metric.sphere (0 : ℂ) ρ) := continuousOn_const.mul hinv
  rw [e, cc_add hρ 2 continuousOn_const hc, cc_const hρ,
    if_neg (by norm_num), cc_const_mul, cc_inv_add hρ 2 hε]
  field_simp
  ring

theorem cc_G1_alpha_sq {ly ρ : ℝ} (hly : 0 < ly) (hρ : 0 < ρ) {ε : ℂ} (hε : 3 * ρ ≤ ‖ε‖) :
    cc ρ 2 (fun α => G1 ly ε α 0 0)
      = (((13 / 12 : ℂ) / ly + ε / 2) / ε ^ 2 - (1 / 2 + ε * ly * (17 / 40 : ℂ)) / ε) / ε ^ 3 := by
  have hε' : ρ < ‖ε‖ := by linarith
  have e : (fun α => G1 ly ε α 0 0) = fun α =>
      (((13 / 12 : ℂ) / ly + ε / 2) + α * (1 / 2 + ε * ly * (17 / 40 : ℂ))) / (ε * (ε + α) * ε) := by
    funext α
    rw [G1_nu_zero hly]
    simp only [add_zero, sub_zero]
  rw [e, cc_two_slice hρ hε']

theorem cc_G1_alpha_nu {ly ρ : ℝ} (hly : 0 < ly) (hρ : 0 < ρ) {ε : ℂ} (hε : 3 * ρ ≤ ‖ε‖) :
    cc ρ 1 (fun α => cc ρ 1 (fun ν => G1 ly ε α ν 0))
      = (((13 / 12 : ℂ) / ly + ε / 2) / ε ^ 2
          - (ly * (19 / 120 : ℂ) + ε * ly ^ 2 * (49 / 288 : ℂ))) / ε ^ 3 := by
  have hε' : ρ < ‖ε‖ := by linarith
  have hε0 : ε ≠ 0 := LR2.ne_zero_of_lt_norm hρ.le hε'
  obtain ⟨b₀, hb₀⟩ : ∃ b : ℂ, b = (13 / 12 : ℂ) / ly + ε / 2 := ⟨_, rfl⟩
  obtain ⟨Φ₀, hΦ₀⟩ : ∃ b : ℂ, b = PhiN ly ε 0 := ⟨_, rfl⟩
  obtain ⟨Φ₁, hΦ₁⟩ : ∃ b : ℂ, b = deriv (PhiN ly ε) 0 := ⟨_, rfl⟩
  have hd : HasDerivAt (PhiN ly ε) Φ₁ 0 := hΦ₁ ▸ (differentiable_PhiN ly ε 0).hasDerivAt
  have inner : ∀ α : ℂ, ‖α‖ = ρ → cc ρ 1 (fun ν => G1 ly ε α ν 0)
      = (ε ^ 3)⁻¹ * (((-b₀ - ε * Φ₀) + α * (ε * Φ₁ - Φ₀)) / (ε + α)) := by
    intro α hα
    have hεα : ε + α ≠ 0 := LR2.add_ne_zero_of_norm_le hε' hα.le
    have e : (fun ν => G1 ly ε α ν 0)
        = fun ν => (b₀ + (α - ν) * PhiN ly ε ν) / (ε * (ε + α) * (ε + ν)) :=
      funext fun ν => by rw [hb₀]; exact G1_w_zero hly ε α ν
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
  have hΦ₀v : Φ₀ = 1 / 2 + ε * ly * (17 / 40 : ℂ) := by rw [hΦ₀, PhiN_zero hly]
  have hΦ₁v : Φ₁ = -(ly * (19 / 120 : ℂ) + ε * ly ^ 2 * (49 / 288 : ℂ)) := by
    rw [hΦ₁, deriv_PhiN_zero hly]
  rw [cc_congr hρ.le 1 inner, LR2.cc_one_affine hρ hε', hΦ₁v, hb₀]
  field_simp
  ring

theorem cc_G1_alpha_w {ly ρ : ℝ} (hly : 0 < ly) (hρ : 0 < ρ) {ε : ℂ} (hε : 3 * ρ ≤ ‖ε‖) :
    cc ρ 1 (fun α => cc ρ 1 (fun w => G1 ly ε α 0 w)) = 2 * ly * (17 / 40 : ℂ) / ε ^ 3 := by
  have hε' : ρ < ‖ε‖ := by linarith
  have hε0 : ε ≠ 0 := LR2.ne_zero_of_lt_norm hρ.le hε'
  have inner : ∀ α : ℂ, ‖α‖ = ρ → cc ρ 1 (fun w => G1 ly ε α 0 w)
      = (ly * (17 / 40 : ℂ) / ε ^ 2) * ((-ε + α * 1) / (ε + α)) := by
    intro α hα
    have hεα : ε + α ≠ 0 := LR2.add_ne_zero_of_norm_le hε' hα.le
    have e : (fun w => G1 ly ε α 0 w) = fun w =>
        ((13 / 12 : ℂ) / ly + ε / 2 + α * (1 / 2 + ε * ly * (17 / 40 : ℂ))) / (ε * (ε + α) * ε)
          + w * (ly * (17 / 40 : ℂ) * (α - ε) / (ε * (ε + α) * ε)
            + w * (-(ly * (17 / 40 : ℂ)) / (ε * (ε + α) * ε))) := by
      funext w
      rw [G1_nu_zero hly]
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
  rw [e1, e2, e3, cc_const_mul, cc_const_mul, cc_const_mul, cc_G1_alpha_sq hly hρ hε,
    cc_G1_alpha_nu hly hρ hε, cc_G1_alpha_w hly hρ hε]
  unfold Xi
  have hly0 : (ly : ℂ) ≠ 0 := by exact_mod_cast hly.ne'
  field_simp
  ring

end BHB.MTP
end
end Src_BHB_MainTP_LeadDD
