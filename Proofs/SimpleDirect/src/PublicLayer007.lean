/- Public analytic layer from Kristian Muri Knausgård's Lean development "A formal proof, assuming the
   Riemann hypothesis, that at least 85.669% of the zeros of the Riemann zeta function are distinct"
   (28 November 2026, Apache-2.0), split by source section into modules for separate compilation.
   NOTICE.md reproduces the original notice and credits and records the one modified line.
   Redistributed by Michael Devine, mike@circumjovial.com, https://circumjovial.com
   SPDX-License-Identifier: Apache-2.0 -/
import PublicLayer006
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section Src_BHB_SW_Siegel

open Complex

noncomputable section

namespace BHB.SW

theorem LFunction_im_eq_zero_of_sq_eq_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hsq : χ ^ 2 = 1) (x : ℝ) : (χ.LFunction x).im = 0 := by
  have hinv : χ⁻¹ = χ := inv_eq_of_mul_eq_one_left (by rw [← sq]; exact hsq)
  have h := BHB.LFacts.LFunction_conj hχ (x : ℂ)
  rw [hinv, Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h.symm

theorem LFunction_re_pos_of_no_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hsq : χ ^ 2 = 1) {β : ℝ} (hβ : β ≤ 1)
    (h : ∀ x : ℝ, β ≤ x → x < 1 → χ.LFunction x ≠ 0) : 0 < (χ.LFunction β).re := by
  set f : ℝ → ℝ := fun x => (χ.LFunction (x : ℂ)).re with hf
  have hcont : Continuous f := Complex.continuous_re.comp
    ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp Complex.continuous_ofReal)
  have hne : ∀ x : ℝ, β ≤ x → f x ≠ 0 := by
    intro x hx h0
    have him := LFunction_im_eq_zero_of_sq_eq_one hχ hsq x
    have hz : χ.LFunction x = 0 := Complex.ext h0 him
    by_cases hx1 : x < 1
    · exact h x hx hx1 hz
    · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ)
        (by simpa using not_lt.mp hx1) hz
  have h2 : 0 < f 2 := by
    have h := BHB.LFacts.norm_LFunction_sub_one_le (χ := χ) (s := ((2:ℝ):ℂ)) (by simp)
    have h' := Zeta23.RvM.pi_sq_div_six_sub_one_lt_one
    have hre : |(χ.LFunction ((2:ℝ):ℂ) - 1).re| ≤ ‖χ.LFunction ((2:ℝ):ℂ) - 1‖ :=
      Complex.abs_re_le_norm _
    rw [Complex.sub_re, Complex.one_re] at hre
    have := abs_lt.mp (lt_of_le_of_lt (hre.trans h) h')
    show 0 < (χ.LFunction ((2:ℝ):ℂ)).re
    linarith [this.1]
  by_contra hneg
  have hneg : f β ≤ 0 := not_lt.mp hneg
  have hβ2 : β ≤ 2 := by linarith
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hβ2 hcont.continuousOn ⟨hneg, h2.le⟩
  exact hne x hx.1 hx0

theorem riemannZeta_real_neg {β : ℝ} (h1 : 1 / 2 ≤ β) (h2 : β < 1) :
    (riemannZeta β).im = 0 ∧ (riemannZeta β).re < 0 := by
  constructor
  · have h := riemannZeta_conj (β : ℂ)
    rw [Complex.conj_ofReal] at h
    exact Complex.conj_eq_iff_im.mp h.symm
  · have hσ : 0 < ((β : ℝ) : ℂ).re := by simp; linarith
    have hs : ((β : ℝ) : ℂ) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hs0 : ((β : ℝ) : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hint := ZetaBnd_aux1b 1 le_rfl (σ := ((β : ℝ) : ℂ).re) (t := ((β : ℝ) : ℂ).im) hσ
    rw [re_add_im] at hint
    simp only [Nat.cast_one, Real.one_rpow] at hint
    rw [← Zeta0EqZeta (N := 1) one_pos hσ hs]
    simp only [riemannZeta0, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero,
      Complex.zero_cpow hs0, Nat.cast_one, Complex.one_cpow, div_one, div_zero, zero_add]
    set J := ∫ x in Set.Ioi (1 : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - x) / (x : ℂ) ^ ((β : ℂ) + 1) with hJ
    have hJn : ‖J‖ ≤ 1 / β := by simpa using hint
    have hβ0 : 0 < β := by linarith
    have hsJ : ((β : ℂ) * J).re ≤ 1 := by
      calc ((β : ℂ) * J).re ≤ ‖(β : ℂ) * J‖ := Complex.re_le_norm _
        _ = β * ‖J‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ0.le]
        _ ≤ β * (1 / β) := by gcongr
        _ = 1 := by field_simp
    have e : (-1 / (1 - (β : ℂ))).re = -1 / (1 - β) := by
      have : (-1 / (1 - (β : ℂ))) = ((-1 / (1 - β) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    simp only [Complex.add_re, Complex.one_re, e]
    have e2 : ((-1 : ℂ) / 2).re = -1 / 2 := by norm_num
    rw [e2]
    have hb : 2 ≤ 1 / (1 - β) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have : -1 / (1 - β) = -(1 / (1 - β)) := by ring
    linarith

theorem siegelF_re_neg {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] {χ₁ : DirichletCharacter ℂ q₁}
    {χ₂ : DirichletCharacter ℂ q₂} (h₁ : χ₁ ≠ 1) (h₂ : χ₂ ≠ 1) (hs₁ : χ₁ ^ 2 = 1)
    (hs₂ : χ₂ ^ 2 = 1) (h₁₂ : prodChar χ₁ χ₂ ≠ 1) {β : ℝ} (hβ : 1 / 2 ≤ β) (hβ1 : β < 1)
    (hz₁ : ∀ x : ℝ, β ≤ x → x < 1 → χ₁.LFunction x ≠ 0)
    (hz₂ : ∀ x : ℝ, β ≤ x → x < 1 → χ₂.LFunction x ≠ 0)
    (hz₁₂ : ∀ x : ℝ, β ≤ x → x < 1 → (prodChar χ₁ χ₂).LFunction x ≠ 0) :
    (siegelF χ₁ χ₂ β).re < 0 := by
  obtain ⟨hz_im, hz_re⟩ := riemannZeta_real_neg hβ hβ1
  have i1 := LFunction_im_eq_zero_of_sq_eq_one h₁ hs₁ β
  have i2 := LFunction_im_eq_zero_of_sq_eq_one h₂ hs₂ β
  have i3 := LFunction_im_eq_zero_of_sq_eq_one h₁₂ (prodChar_sq hs₁ hs₂) β
  have p1 := LFunction_re_pos_of_no_zero h₁ hs₁ hβ1.le hz₁
  have p2 := LFunction_re_pos_of_no_zero h₂ hs₂ hβ1.le hz₂
  have p3 := LFunction_re_pos_of_no_zero h₁₂ (prodChar_sq hs₁ hs₂) hβ1.le hz₁₂
  unfold siegelF
  simp only [Complex.mul_re, Complex.mul_im, hz_im, i1, i2, i3, mul_zero, zero_mul, sub_zero,
    add_zero]
  have hpos : 0 < (χ₁.LFunction β).re * (χ₂.LFunction β).re
      * ((prodChar χ₁ χ₂).LFunction β).re := by positivity
  nlinarith

theorem prod_primeFactors_one_sub_inv_ge (δ : ℝ) (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧
    ∀ q : ℕ, 0 < q → c * (q : ℝ) ^ (-δ) ≤ ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
  set N : ℕ := ⌈(2 : ℝ) ^ (1 / δ)⌉₊ with hN
  refine ⟨(1 / 2 : ℝ) ^ N, by positivity, fun q hq => ?_⟩

  have hterm : ∀ p ∈ q.primeFactors,
      (if p < N then (1 / 2 : ℝ) else 1) * (p : ℝ) ^ (-δ) ≤ 1 - (p : ℝ)⁻¹ := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hhalf : (1 / 2 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by
      have : (p : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hp2
      linarith
    have hle1 : (p : ℝ) ^ (-δ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hpos : 0 ≤ (p : ℝ) ^ (-δ) := Real.rpow_nonneg hp0.le _
    split_ifs with hpN
    · nlinarith
    · rw [one_mul]
      refine le_trans ?_ hhalf
      have hNp : (2 : ℝ) ^ (1 / δ) ≤ p :=
        (Nat.le_ceil _).trans (by exact_mod_cast not_lt.mp hpN)
      have h2 : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
        calc (2 : ℝ) = ((2 : ℝ) ^ (1 / δ)) ^ δ := by
              rw [← Real.rpow_mul (by norm_num)]
              rw [one_div, inv_mul_cancel₀ hδ.ne', Real.rpow_one]
          _ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hNp hδ.le
      rw [Real.rpow_neg hp0.le, one_div]
      exact inv_anti₀ (by norm_num) h2
  have hprod : ∏ p ∈ q.primeFactors, ((if p < N then (1 / 2 : ℝ) else 1) * (p : ℝ) ^ (-δ))
      ≤ ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
    refine Finset.prod_le_prod (fun p hp => ?_) hterm
    have : (0 : ℝ) ≤ (p : ℝ) ^ (-δ) := Real.rpow_nonneg (Nat.cast_nonneg p) _
    split_ifs <;> positivity
  refine le_trans ?_ hprod
  rw [Finset.prod_mul_distrib]
  have h1 : (1 / 2 : ℝ) ^ N ≤ ∏ p ∈ q.primeFactors, (if p < N then (1 / 2 : ℝ) else 1) := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    calc (q.primeFactors.filter (· < N)).card ≤ (Finset.range N).card :=
          Finset.card_le_card (fun p hp => by
            simp only [Finset.mem_filter] at hp
            exact Finset.mem_range.mpr hp.2)
      _ = N := Finset.card_range N
  have h2 : (q : ℝ) ^ (-δ) ≤ ∏ p ∈ q.primeFactors, (p : ℝ) ^ (-δ) := by
    rw [Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p)]
    have hdvd : ∏ p ∈ q.primeFactors, p ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
    have hpos : 0 < ∏ p ∈ q.primeFactors, p :=
      Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    have hcast : ∏ p ∈ q.primeFactors, (p : ℝ) = ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hcast]
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hpos) (by exact_mod_cast hdvd)
      (by linarith)
  exact mul_le_mul h1 h2 (Real.rpow_nonneg (Nat.cast_nonneg q) _)
    (Finset.prod_nonneg (fun p _ => by split_ifs <;> positivity))

theorem char_prime_eq_zero_of_dvd {q : ℕ} (χ : DirichletCharacter ℂ q) {p : ℕ} (hp : p.Prime)
    (hpq : p ∣ q) : χ (p : ZMod q) = 0 :=
  MulChar.map_nonunit χ (fun hu => (ZMod.isUnit_prime_iff_not_dvd hp).mp hu hpq)

theorem norm_LFunction_one_ge_of_prodChar_eq_one {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂} (h₁ : χ₁ ≠ 1) (h₂ : χ₂ ≠ 1)
    (hs₁ : χ₁ ^ 2 = 1) (h₁₂ : prodChar χ₁ χ₂ = 1) :
    ‖χ₁.LFunction 1‖ * ∏ p ∈ q₂.primeFactors, (1 - (p : ℝ)⁻¹)
      ≤ 2 ^ q₁ * ‖χ₂.LFunction 1‖ := by
  have hd1 : q₁ ∣ q₁ * q₂ := Dvd.intro q₂ rfl
  have hd2 : q₂ ∣ q₁ * q₂ := Dvd.intro_left q₁ rfl
  have heq : DirichletCharacter.changeLevel hd2 χ₂ = DirichletCharacter.changeLevel hd1 χ₁ := by
    have h12 : DirichletCharacter.changeLevel hd1 χ₁ * DirichletCharacter.changeLevel hd2 χ₂ = 1 :=
      h₁₂
    have hsq : DirichletCharacter.changeLevel hd1 χ₁ * DirichletCharacter.changeLevel hd1 χ₁ = 1 := by
      rw [← sq, ← map_pow, hs₁, map_one]
    calc DirichletCharacter.changeLevel hd2 χ₂
        = (DirichletCharacter.changeLevel hd1 χ₁ * DirichletCharacter.changeLevel hd1 χ₁)
            * DirichletCharacter.changeLevel hd2 χ₂ := by rw [hsq, one_mul]
      _ = DirichletCharacter.changeLevel hd1 χ₁
            * (DirichletCharacter.changeLevel hd1 χ₁ * DirichletCharacter.changeLevel hd2 χ₂) :=
          mul_assoc _ _ _
      _ = DirichletCharacter.changeLevel hd1 χ₁ := by rw [h12, mul_one]
  have hL1 := DirichletCharacter.LFunction_changeLevel hd1 χ₁ (s := 1) (.inl h₁)
  have hL2 := DirichletCharacter.LFunction_changeLevel hd2 χ₂ (s := 1) (.inl h₂)
  rw [heq, hL1] at hL2
  have hn := congrArg norm hL2
  rw [norm_mul, norm_mul, norm_prod, norm_prod] at hn
  have hq₁ : q₁ ≠ 0 := NeZero.ne q₁
  have hq₂ : q₂ ≠ 0 := NeZero.ne q₂
  have hpf : (q₁ * q₂).primeFactors = q₁.primeFactors ∪ q₂.primeFactors :=
    Nat.primeFactors_mul hq₁ hq₂

  have hpinv : ∀ p : ℕ, p.Prime → ‖(p : ℂ) ^ (-(1 : ℂ))‖ = (p : ℝ)⁻¹ := by
    intro p _
    rw [Complex.cpow_neg_one, norm_inv, Complex.norm_natCast]
  have hlow : ∏ p ∈ q₂.primeFactors, (1 - (p : ℝ)⁻¹)
      ≤ ∏ p ∈ (q₁ * q₂).primeFactors, ‖1 - χ₁ (p : ZMod q₁) * (p : ℂ) ^ (-(1 : ℂ))‖ := by
    have e : ∏ p ∈ q₂.primeFactors, (1 - (p : ℝ)⁻¹)
        = ∏ p ∈ (q₁ * q₂).primeFactors,
            (if p ∈ q₂.primeFactors then (1 - (p : ℝ)⁻¹) else 1) := by
      rw [Finset.prod_ite_mem, hpf, Finset.union_inter_cancel_right]
    rw [e]
    refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
    · have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hpp.one_le)
      split_ifs
      · linarith
      · exact zero_le_one
    · have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hinv0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
      by_cases hp1 : p ∣ q₁
      · rw [char_prime_eq_zero_of_dvd χ₁ hpp hp1, zero_mul, sub_zero, norm_one]
        split_ifs
        · linarith
        · exact le_rfl
      · have hp2 : p ∈ q₂.primeFactors := by
          rw [hpf, Finset.mem_union] at hp
          rcases hp with hp | hp
          · exact absurd (Nat.dvd_of_mem_primeFactors hp) hp1
          · exact hp
        rw [if_pos hp2]
        have hnm : ‖χ₁ (p : ZMod q₁) * (p : ℂ) ^ (-(1 : ℂ))‖ ≤ (p : ℝ)⁻¹ := by
          rw [norm_mul, hpinv p hpp]
          exact mul_le_of_le_one_left hinv0 (DirichletCharacter.norm_le_one χ₁ _)
        have := norm_sub_norm_le (1 : ℂ) (χ₁ (p : ZMod q₁) * (p : ℂ) ^ (-(1 : ℂ)))
        rw [norm_one] at this
        linarith
  have hupp : ∏ p ∈ (q₁ * q₂).primeFactors, ‖1 - χ₂ (p : ZMod q₂) * (p : ℂ) ^ (-(1 : ℂ))‖
      ≤ 2 ^ q₁ := by
    have e : ∏ p ∈ (q₁ * q₂).primeFactors, (if p ∈ q₁.primeFactors then (2 : ℝ) else 1)
        = 2 ^ q₁.primeFactors.card := by
      rw [Finset.prod_ite_mem, hpf, Finset.union_comm, Finset.union_inter_cancel_right,
        Finset.prod_const]
    have hcard : q₁.primeFactors.card ≤ q₁ := by
      calc q₁.primeFactors.card ≤ (Finset.Icc 1 q₁).card :=
            Finset.card_le_card (fun p hp => Finset.mem_Icc.mpr
              ⟨(Nat.prime_of_mem_primeFactors hp).one_le, Nat.le_of_mem_primeFactors hp⟩)
        _ = q₁ := by simp
    calc ∏ p ∈ (q₁ * q₂).primeFactors, ‖1 - χ₂ (p : ZMod q₂) * (p : ℂ) ^ (-(1 : ℂ))‖
        ≤ ∏ p ∈ (q₁ * q₂).primeFactors, (if p ∈ q₁.primeFactors then (2 : ℝ) else 1) := by
          refine Finset.prod_le_prod (fun p _ => norm_nonneg _) (fun p hp => ?_)
          have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
          have hinv0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
          have hinv1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hpp.one_le)
          by_cases hp2 : p ∣ q₂
          · rw [char_prime_eq_zero_of_dvd χ₂ hpp hp2, zero_mul, sub_zero, norm_one]
            split_ifs
            · norm_num
            · exact le_rfl
          · have hp1 : p ∈ q₁.primeFactors := by
              rw [hpf, Finset.mem_union] at hp
              rcases hp with hp | hp
              · exact hp
              · exact absurd (Nat.dvd_of_mem_primeFactors hp) hp2
            rw [if_pos hp1]
            have hnm : ‖χ₂ (p : ZMod q₂) * (p : ℂ) ^ (-(1 : ℂ))‖ ≤ (p : ℝ)⁻¹ := by
              rw [norm_mul, hpinv p hpp]
              exact mul_le_of_le_one_left hinv0 (DirichletCharacter.norm_le_one χ₂ _)
            have := norm_sub_le (1 : ℂ) (χ₂ (p : ZMod q₂) * (p : ℂ) ^ (-(1 : ℂ)))
            rw [norm_one] at this
            linarith
      _ = 2 ^ q₁.primeFactors.card := e
      _ ≤ 2 ^ q₁ := pow_le_pow_right₀ (by norm_num) hcard
  calc ‖χ₁.LFunction 1‖ * ∏ p ∈ q₂.primeFactors, (1 - (p : ℝ)⁻¹)
      ≤ ‖χ₁.LFunction 1‖
          * ∏ p ∈ (q₁ * q₂).primeFactors, ‖1 - χ₁ (p : ZMod q₁) * (p : ℂ) ^ (-(1 : ℂ))‖ :=
        mul_le_mul_of_nonneg_left hlow (norm_nonneg _)
    _ = ‖χ₂.LFunction 1‖
          * ∏ p ∈ (q₁ * q₂).primeFactors, ‖1 - χ₂ (p : ZMod q₂) * (p : ℂ) ^ (-(1 : ℂ))‖ := hn
    _ ≤ ‖χ₂.LFunction 1‖ * 2 ^ q₁ := mul_le_mul_of_nonneg_left hupp (norm_nonneg _)
    _ = 2 ^ q₁ * ‖χ₂.LFunction 1‖ := mul_comm _ _

theorem siegel_pair_bound : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (q₁ q₂ : ℕ) [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂),
    χ₁ ≠ 1 → χ₂ ≠ 1 → χ₁ ^ 2 = 1 → χ₂ ^ 2 = 1 → prodChar χ₁ χ₂ ≠ 1 →
    ∀ β : ℝ, 7 / 8 ≤ β → β < 1 → (siegelF χ₁ χ₂ β).re ≤ 0 →
      (1 - β) * ((q₁ : ℝ) * q₂) ^ (-(8 * (1 - β)))
        ≤ C₁ * Real.log (2 * q₁) * Real.log (2 * q₁ * q₂) * ‖χ₂.LFunction 1‖ := by
  obtain ⟨C₀, hC₀, hmain⟩ := siegel_main_inequality
  obtain ⟨C, hC, hup⟩ := norm_LFunction_one_le_log
  refine ⟨2 * C₀ * C ^ 2, by positivity,
    fun q₁ q₂ _ _ χ₁ χ₂ h₁ h₂ hs₁ hs₂ h₁₂ β hβ hβ1 hF => ?_⟩
  have hm := hmain q₁ q₂ χ₁ χ₂ h₁ h₂ hs₁ hs₂ h₁₂ β hβ hβ1
  have hq1 : (1 : ℝ) ≤ q₁ := by exact_mod_cast NeZero.pos q₁
  have hq2 : (1 : ℝ) ≤ q₂ := by exact_mod_cast NeZero.pos q₂
  have hQ : 0 < (q₁ : ℝ) * q₂ := by positivity
  have h1β : 0 < 1 - β := by linarith
  set e : ℝ := 8 * (1 - β) with he
  set lam : ℝ := ‖siegelLam χ₁ χ₂‖ with hlam
  set P : ℝ := ((q₁ : ℝ) * q₂) ^ e with hP
  have hP0 : 0 < P := Real.rpow_pos_of_pos hQ _
  have h3 : 1 / 2 ≤ C₀ * lam * P / (1 - β) := by linarith
  have h4 : 1 - β ≤ 2 * C₀ * lam * P := by
    rw [le_div_iff₀ h1β] at h3
    linarith
  have hpow : P * ((q₁ : ℝ) * q₂) ^ (-e) = 1 := by
    rw [hP, ← Real.rpow_add hQ, add_neg_cancel, Real.rpow_zero]
  have h5 : (1 - β) * ((q₁ : ℝ) * q₂) ^ (-e) ≤ 2 * C₀ * lam := by
    calc (1 - β) * ((q₁ : ℝ) * q₂) ^ (-e)
        ≤ 2 * C₀ * lam * P * ((q₁ : ℝ) * q₂) ^ (-e) :=
          mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hQ.le _)
      _ = 2 * C₀ * lam := by rw [mul_assoc, hpow, mul_one]
  have hl1 := hup q₁ χ₁ h₁
  have hl12 := hup (q₁ * q₂) (prodChar χ₁ χ₂) h₁₂
  have hcast : (2 : ℝ) * ((q₁ * q₂ : ℕ) : ℝ) = 2 * q₁ * q₂ := by push_cast; ring
  rw [hcast] at hl12
  have hlog1 : 0 ≤ Real.log (2 * q₁) := Real.log_nonneg (by linarith)
  have hlog12 : 0 ≤ Real.log (2 * q₁ * q₂) := Real.log_nonneg (by nlinarith)
  have hlam_le : lam ≤ (C * Real.log (2 * q₁)) * ‖χ₂.LFunction 1‖
      * (C * Real.log (2 * q₁ * q₂)) := by
    rw [hlam, siegelLam, norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hl1 (norm_nonneg _)) hl12 (norm_nonneg _)
      (mul_nonneg (mul_nonneg hC.le hlog1) (norm_nonneg _))
  calc (1 - β) * ((q₁ : ℝ) * q₂) ^ (-e) ≤ 2 * C₀ * lam := h5
    _ ≤ 2 * C₀ * ((C * Real.log (2 * q₁)) * ‖χ₂.LFunction 1‖
          * (C * Real.log (2 * q₁ * q₂))) := mul_le_mul_of_nonneg_left hlam_le (by positivity)
    _ = 2 * C₀ * C ^ 2 * Real.log (2 * q₁) * Real.log (2 * q₁ * q₂) * ‖χ₂.LFunction 1‖ := by
        ring

theorem siegel_of_good_pair (ε : ℝ) (hε : 0 < ε) (q₁ : ℕ) [NeZero q₁]
    (χ₁ : DirichletCharacter ℂ q₁) (h₁ : χ₁ ≠ 1) (hs₁ : χ₁ ^ 2 = 1) (β : ℝ) (hβ : 7 / 8 ≤ β)
    (hβ1 : β < 1) (hβε : 8 * (1 - β) ≤ ε / 2)
    (hF : ∀ (q₂ : ℕ) [NeZero q₂] (χ₂ : DirichletCharacter ℂ q₂), χ₂ ≠ 1 → χ₂ ^ 2 = 1 →
      prodChar χ₁ χ₂ ≠ 1 → (siegelF χ₁ χ₂ β).re ≤ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q₂ : ℕ) [NeZero q₂] (χ₂ : DirichletCharacter ℂ q₂),
      χ₂ ≠ 1 → χ₂ ^ 2 = 1 → c * (q₂ : ℝ) ^ (-ε) ≤ ‖χ₂.LFunction 1‖ := by
  obtain ⟨C₁, hC₁, hpair⟩ := siegel_pair_bound
  obtain ⟨c₅, hc₅, hprod⟩ := prod_primeFactors_one_sub_inv_ge ε hε
  have hq1 : (1 : ℝ) ≤ q₁ := by exact_mod_cast NeZero.pos q₁
  have hq10 : (0 : ℝ) < q₁ := by linarith
  have hL1 : 0 < ‖χ₁.LFunction 1‖ :=
    norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero h₁)
  have hlog1 : 0 < Real.log (2 * q₁) := Real.log_pos (by linarith)
  have h1β : 0 < 1 - β := by linarith
  set a : ℝ := ε / 2 with ha
  have ha0 : 0 < a := by positivity

  set D : ℝ := C₁ * Real.log (2 * q₁) * ((2 * q₁ : ℝ) ^ a / a) with hD
  set E : ℝ := (1 - β) * (q₁ : ℝ) ^ (-a) with hE
  have hD0 : 0 < D := by
    have : 0 < (2 * q₁ : ℝ) ^ a := Real.rpow_pos_of_pos (by linarith) _
    positivity
  have hE0 : 0 < E := mul_pos h1β (Real.rpow_pos_of_pos hq10 _)
  set cA : ℝ := E / D with hcA
  set cB : ℝ := ‖χ₁.LFunction 1‖ * c₅ / 2 ^ q₁ with hcB
  have hcA0 : 0 < cA := div_pos hE0 hD0
  have hcB0 : 0 < cB := by positivity
  refine ⟨min cA cB, lt_min hcA0 hcB0, fun q₂ _ χ₂ h₂ hs₂ => ?_⟩
  have hq2 : (1 : ℝ) ≤ q₂ := by exact_mod_cast NeZero.pos q₂
  have hq20 : (0 : ℝ) < q₂ := by linarith
  have hqε : 0 < (q₂ : ℝ) ^ (-ε) := Real.rpow_pos_of_pos hq20 _
  by_cases h₁₂ : prodChar χ₁ χ₂ = 1
  ·
    have h6 := norm_LFunction_one_ge_of_prodChar_eq_one h₁ h₂ hs₁ h₁₂
    have h5 := hprod q₂ (NeZero.pos q₂)
    have h2pow : (0 : ℝ) < 2 ^ q₁ := by positivity
    calc min cA cB * (q₂ : ℝ) ^ (-ε) ≤ cB * (q₂ : ℝ) ^ (-ε) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hqε.le
      _ = ‖χ₁.LFunction 1‖ * (c₅ * (q₂ : ℝ) ^ (-ε)) / 2 ^ q₁ := by rw [hcB]; ring
      _ ≤ ‖χ₁.LFunction 1‖ * (∏ p ∈ q₂.primeFactors, (1 - (p : ℝ)⁻¹)) / 2 ^ q₁ := by
          gcongr
      _ ≤ ‖χ₂.LFunction 1‖ := by
          rw [div_le_iff₀ h2pow]
          linarith
  ·
    have h7 := hpair q₁ q₂ χ₁ χ₂ h₁ h₂ hs₁ hs₂ h₁₂ β hβ hβ1 (hF q₂ χ₂ h₂ hs₂ h₁₂)
    have hQ1 : (1 : ℝ) ≤ (q₁ : ℝ) * q₂ := by nlinarith

    have hleft : E * (q₂ : ℝ) ^ (-a) ≤ (1 - β) * ((q₁ : ℝ) * q₂) ^ (-(8 * (1 - β))) := by
      have h1 : ((q₁ : ℝ) * q₂) ^ (-a) ≤ ((q₁ : ℝ) * q₂) ^ (-(8 * (1 - β))) :=
        Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
      have h2 : ((q₁ : ℝ) * q₂) ^ (-a) = (q₁ : ℝ) ^ (-a) * (q₂ : ℝ) ^ (-a) :=
        Real.mul_rpow hq10.le hq20.le
      calc E * (q₂ : ℝ) ^ (-a) = (1 - β) * (((q₁ : ℝ) * q₂) ^ (-a)) := by rw [hE, h2]; ring
        _ ≤ (1 - β) * ((q₁ : ℝ) * q₂) ^ (-(8 * (1 - β))) :=
          mul_le_mul_of_nonneg_left h1 h1β.le

    have hlog12 : Real.log (2 * q₁ * q₂) ≤ (2 * q₁ : ℝ) ^ a / a * (q₂ : ℝ) ^ a := by
      have h := Real.log_le_rpow_div (x := 2 * (q₁ : ℝ) * q₂) (by positivity) ha0
      rw [Real.mul_rpow (by positivity) hq20.le] at h
      calc Real.log (2 * q₁ * q₂) ≤ (2 * q₁ : ℝ) ^ a * (q₂ : ℝ) ^ a / a := h
        _ = (2 * q₁ : ℝ) ^ a / a * (q₂ : ℝ) ^ a := by ring
    have hright : C₁ * Real.log (2 * q₁) * Real.log (2 * q₁ * q₂) * ‖χ₂.LFunction 1‖
        ≤ D * (q₂ : ℝ) ^ a * ‖χ₂.LFunction 1‖ := by
      have : C₁ * Real.log (2 * q₁) * Real.log (2 * q₁ * q₂)
          ≤ C₁ * Real.log (2 * q₁) * ((2 * q₁ : ℝ) ^ a / a * (q₂ : ℝ) ^ a) :=
        mul_le_mul_of_nonneg_left hlog12 (by positivity)
      calc C₁ * Real.log (2 * q₁) * Real.log (2 * q₁ * q₂) * ‖χ₂.LFunction 1‖
          ≤ C₁ * Real.log (2 * q₁) * ((2 * q₁ : ℝ) ^ a / a * (q₂ : ℝ) ^ a)
              * ‖χ₂.LFunction 1‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
        _ = D * (q₂ : ℝ) ^ a * ‖χ₂.LFunction 1‖ := by rw [hD]; ring
    have hkey : E * (q₂ : ℝ) ^ (-a) ≤ D * (q₂ : ℝ) ^ a * ‖χ₂.LFunction 1‖ :=
      hleft.trans (h7.trans hright)
    have hqa : 0 < (q₂ : ℝ) ^ (-a) := Real.rpow_pos_of_pos hq20 _
    have hcancel : (q₂ : ℝ) ^ a * (q₂ : ℝ) ^ (-a) = 1 := by
      rw [← Real.rpow_add hq20, add_neg_cancel, Real.rpow_zero]
    have hdouble : (q₂ : ℝ) ^ (-a) * (q₂ : ℝ) ^ (-a) = (q₂ : ℝ) ^ (-ε) := by
      rw [← Real.rpow_add hq20]
      congr 1
      rw [ha]; ring
    have hkey2 : E * (q₂ : ℝ) ^ (-ε) ≤ D * ‖χ₂.LFunction 1‖ := by
      calc E * (q₂ : ℝ) ^ (-ε) = E * (q₂ : ℝ) ^ (-a) * (q₂ : ℝ) ^ (-a) := by
            rw [← hdouble]; ring
        _ ≤ D * (q₂ : ℝ) ^ a * ‖χ₂.LFunction 1‖ * (q₂ : ℝ) ^ (-a) :=
            mul_le_mul_of_nonneg_right hkey hqa.le
        _ = D * ‖χ₂.LFunction 1‖ * ((q₂ : ℝ) ^ a * (q₂ : ℝ) ^ (-a)) := by ring
        _ = D * ‖χ₂.LFunction 1‖ := by rw [hcancel, mul_one]
    calc min cA cB * (q₂ : ℝ) ^ (-ε) ≤ cA * (q₂ : ℝ) ^ (-ε) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hqε.le
      _ = E * (q₂ : ℝ) ^ (-ε) / D := by rw [hcA]; ring
      _ ≤ ‖χ₂.LFunction 1‖ := by
          rw [div_le_iff₀ hD0]
          linarith

theorem siegel (ε : ℝ) (hε : 0 < ε) : ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ ≠ 1 → χ ^ 2 = 1 → c * (q : ℝ) ^ (-ε) ≤ ‖χ.LFunction 1‖ := by
  set δ : ℝ := min (ε / 16) (1 / 8) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ ≤ 1 / 8 := min_le_right _ _
  have hδ2 : δ ≤ ε / 16 := min_le_left _ _
  by_cases hA : ∃ (q₁ : ℕ) (_ : NeZero q₁) (χ₁ : DirichletCharacter ℂ q₁) (β : ℝ),
      χ₁ ≠ 1 ∧ χ₁ ^ 2 = 1 ∧ 1 - δ < β ∧ β < 1 ∧ χ₁.LFunction β = 0
  ·
    obtain ⟨q₁, _, χ₁, β, h₁, hs₁, hβ, hβ1, hzero⟩ := hA
    refine siegel_of_good_pair ε hε q₁ χ₁ h₁ hs₁ β (by linarith) hβ1 (by linarith) ?_
    intro q₂ _ χ₂ _ _ _
    have h0 : siegelF χ₁ χ₂ β = 0 := by simp [siegelF, hzero]
    rw [h0]
    simp
  · by_cases hB : ∃ (q₁ : ℕ) (_ : NeZero q₁) (χ₁ : DirichletCharacter ℂ q₁), χ₁ ≠ 1 ∧ χ₁ ^ 2 = 1
    ·
      obtain ⟨q₁, _, χ₁, h₁, hs₁⟩ := hB
      have hnz : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → χ ^ 2 = 1 →
          ∀ x : ℝ, 1 - δ < x → x < 1 → χ.LFunction x ≠ 0 := by
        intro q _ χ hχ hsq x hx hx1 h0
        exact hA ⟨q, inferInstance, χ, x, hχ, hsq, hx, hx1, h0⟩
      refine siegel_of_good_pair ε hε q₁ χ₁ h₁ hs₁ (1 - δ / 2) (by linarith) (by linarith)
        (by linarith) ?_
      intro q₂ _ χ₂ h₂ hs₂ h₁₂
      exact (siegelF_re_neg h₁ h₂ hs₁ hs₂ h₁₂ (by linarith) (by linarith)
        (fun x hx hx1 => hnz q₁ χ₁ h₁ hs₁ x (by linarith) hx1)
        (fun x hx hx1 => hnz q₂ χ₂ h₂ hs₂ x (by linarith) hx1)
        (fun x hx hx1 => hnz (q₁ * q₂) (prodChar χ₁ χ₂) h₁₂ (prodChar_sq hs₁ hs₂) x
          (by linarith) hx1)).le
    ·
      refine ⟨1, one_pos, fun q _ χ hχ hsq => ?_⟩
      exact absurd ⟨q, inferInstance, χ, hχ, hsq⟩ hB

end BHB.SW
end
end Src_BHB_SW_Siegel

section Src_BHB_SW_Perron

open Complex
open ArithmeticFunction (vonMangoldt)

noncomputable section

namespace BHB.SW

theorem perron_kernel {c : ℝ} (hc : 0 < c) {y : ℝ} (hy : 0 < y) :
    (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
      = ((max (1 - y⁻¹) 0 : ℝ) : ℂ) := by
  set g : ℝ → ℂ := fun u => (Set.Ioc (0:ℝ) 1).indicator (fun _ => (1:ℂ)) u
    - (Set.Ioc (0:ℝ) 1).indicator (fun t : ℝ => (t:ℂ) ^ (1:ℂ)) u with hg
  have hM : ∀ s : ℂ, 0 < s.re → HasMellin g s (1 / (s * (s + 1))) := by
    intro s hs
    have h1 := hasMellin_one_Ioc hs
    have h2 := hasMellin_cpow_Ioc 1 (s := s) (by simp; linarith)
    have h3 := hasMellin_sub h1.1 h2.1
    rw [h1.2, h2.2] at h3
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    have hs1 : s + 1 ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    have e : 1 / (s * (s + 1)) = 1 / s - 1 / (s + 1) := by
      field_simp
      ring
    rw [e]
    exact h3
  have hgx : ∀ u : ℝ, 0 < u → g u = ((max (1 - u) 0 : ℝ) : ℂ) := by
    intro u hu
    by_cases h1 : u ≤ 1
    · simp [hg, Set.indicator, Set.mem_Ioc, hu, h1]
    · have h1' : 1 - u ≤ 0 := by linarith [not_le.mp h1]
      simp [hg, Set.indicator, Set.mem_Ioc, hu, h1, max_eq_right h1']
  have hpos : 0 < y⁻¹ := inv_pos.mpr hy
  have hcont : ContinuousAt g y⁻¹ := by
    have h : g =ᶠ[nhds y⁻¹] fun u => ((max (1 - u) 0 : ℝ) : ℂ) := by
      filter_upwards [lt_mem_nhds hpos] with u hu using hgx u hu
    exact ContinuousAt.congr (by fun_prop) h.symm
  have hVI : Complex.VerticalIntegrable (mellin g) c := by
    unfold Complex.VerticalIntegrable
    have hfun : (fun t : ℝ => mellin g ((c : ℂ) + t * I))
        = fun t : ℝ => 1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
      funext t
      exact (hM _ (by simp [hc])).2
    rw [hfun]
    have hn1 : ∀ t : ℝ, ‖(c : ℂ) + t * I‖ = Real.sqrt (c ^ 2 + t ^ 2) := fun t => by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      simp
    have hn2 : ∀ t : ℝ, ‖(c : ℂ) + t * I + 1‖ = Real.sqrt ((c + 1) ^ 2 + t ^ 2) := fun t => by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      simp
    have hprod : ∀ t : ℝ, c ^ 2 + t ^ 2 ≤ ‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I + 1‖ := fun t => by
      rw [hn1, hn2]
      have h0 : 0 ≤ c ^ 2 + t ^ 2 := by positivity
      calc c ^ 2 + t ^ 2 = Real.sqrt (c ^ 2 + t ^ 2) * Real.sqrt (c ^ 2 + t ^ 2) :=
            (Real.mul_self_sqrt h0).symm
        _ ≤ Real.sqrt (c ^ 2 + t ^ 2) * Real.sqrt ((c + 1) ^ 2 + t ^ 2) := by
            gcongr
            nlinarith
    have hc2 : 0 < c ^ 2 := by positivity
    have hcont : Continuous fun t : ℝ => 1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
      apply Continuous.div continuous_const (by fun_prop)
      intro t h0
      have h1 := hprod t
      rw [← norm_mul, h0, norm_zero] at h1
      nlinarith [sq_nonneg t]
    refine MeasureTheory.Integrable.mono' (integrable_inv_one_add_sq.const_mul (max 1 (1 / c ^ 2)))
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    have hpos : 0 < c ^ 2 + t ^ 2 := by positivity
    have hK1 : (1 : ℝ) ≤ max 1 (1 / c ^ 2) := le_max_left _ _
    have hK2 : 1 / c ^ 2 ≤ max 1 (1 / c ^ 2) := le_max_right _ _
    have hK3 : 1 ≤ max 1 (1 / c ^ 2) * c ^ 2 := by
      calc (1 : ℝ) = 1 / c ^ 2 * c ^ 2 := by field_simp
        _ ≤ max 1 (1 / c ^ 2) * c ^ 2 := by gcongr
    rw [norm_div, norm_one, norm_mul]
    calc 1 / (‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I + 1‖) ≤ 1 / (c ^ 2 + t ^ 2) := by
          gcongr
          exact hprod t
      _ ≤ max 1 (1 / c ^ 2) * (1 + t ^ 2)⁻¹ := by
          have h1t : 0 < 1 + t ^ 2 := by positivity
          have hmain : 1 + t ^ 2 ≤ max 1 (1 / c ^ 2) * (c ^ 2 + t ^ 2) := by
            nlinarith [sq_nonneg t]
          rw [div_le_iff₀ hpos]
          calc (1 : ℝ) = (1 + t ^ 2) * (1 + t ^ 2)⁻¹ := (mul_inv_cancel₀ h1t.ne').symm
            _ ≤ (max 1 (1 / c ^ 2) * (c ^ 2 + t ^ 2)) * (1 + t ^ 2)⁻¹ := by gcongr
            _ = max 1 (1 / c ^ 2) * (1 + t ^ 2)⁻¹ * (c ^ 2 + t ^ 2) := by ring
  have key := mellinInv_mellin_eq c g hpos (hM c (by simpa using hc)).1 hVI hcont
  rw [hgx _ hpos] at key
  rw [← key, mellinInv]
  rw [Complex.real_smul]
  congr 1
  · push_cast; ring
  · congr 1
    funext t
    rw [(hM _ (by simp [hc])).2, smul_eq_mul]
    have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    have e : ((y⁻¹ : ℝ) : ℂ) ^ (-((c : ℂ) + t * I)) = (y : ℂ) ^ ((c : ℂ) + t * I) := by
      rw [Complex.ofReal_inv, Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hy.le]; exact Real.pi_pos.ne), Complex.cpow_neg, inv_inv]
    rw [e]
    ring

namespace Perron

def twistLam {q : ℕ} (χ : DirichletCharacter ℂ q) : ℕ → ℂ :=
  (fun n : ℕ => (χ n : ℂ)) * (fun n : ℕ => (vonMangoldt n : ℂ))

theorem twistLam_apply {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    twistLam χ n = χ n * (vonMangoldt n : ℂ) := rfl

theorem neg_logDeriv_LFunction_eq_LSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) :
    -(deriv χ.LFunction s / χ.LFunction s) = LSeries (twistLam χ) s := by
  unfold twistLam
  rw [DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs,
    DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
    DirichletCharacter.LFunction_eq_LSeries χ hs, neg_div]

theorem LSeriesSummable_twistLam {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (twistLam χ) s :=
  DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs

theorem norm_term_twistLam_le {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℕ) :
    ‖LSeries.term (twistLam χ) s n‖
      ≤ ‖LSeries.term (fun n : ℕ => (vonMangoldt n : ℂ)) (s.re : ℂ) n‖ := by
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs with h
  · exact le_rfl
  · rw [Complex.ofReal_re, twistLam_apply, norm_mul]
    gcongr
    calc ‖(χ n : ℂ)‖ * ‖(vonMangoldt n : ℂ)‖ ≤ 1 * ‖(vonMangoldt n : ℂ)‖ := by
          gcongr
          exact DirichletCharacter.norm_le_one χ _
      _ = ‖(vonMangoldt n : ℂ)‖ := one_mul _

theorem twistLam_zero {q : ℕ} (χ : DirichletCharacter ℂ q) : twistLam χ 0 = 0 := by
  simp [twistLam_apply]

theorem re_line (c t : ℝ) : ((c : ℂ) + t * I).re = c := by simp

theorem line_ne_zero {c : ℝ} (hc : 0 < c) (t : ℝ) : (c : ℂ) + t * I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [re_line] at this
  simp at this
  linarith

theorem line_add_one_ne_zero {c : ℝ} (hc : 0 < c) (t : ℝ) : (c : ℂ) + t * I + 1 ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

theorem sq_add_sq_le_norm_mul {c : ℝ} (hc : 0 < c) (t : ℝ) :
    c ^ 2 + t ^ 2 ≤ ‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I + 1‖ := by
  have hn1 : ‖(c : ℂ) + t * I‖ = Real.sqrt (c ^ 2 + t ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp
  have hn2 : ‖(c : ℂ) + t * I + 1‖ = Real.sqrt ((c + 1) ^ 2 + t ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp
  rw [hn1, hn2]
  have h0 : 0 ≤ c ^ 2 + t ^ 2 := by positivity
  calc c ^ 2 + t ^ 2 = Real.sqrt (c ^ 2 + t ^ 2) * Real.sqrt (c ^ 2 + t ^ 2) :=
        (Real.mul_self_sqrt h0).symm
    _ ≤ Real.sqrt (c ^ 2 + t ^ 2) * Real.sqrt ((c + 1) ^ 2 + t ^ 2) := by
        gcongr
        nlinarith

theorem norm_kernel_le {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ‖1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))‖ ≤ 1 / (c ^ 2 + t ^ 2) := by
  have hpos : 0 < c ^ 2 + t ^ 2 := by positivity
  rw [norm_div, norm_one, norm_mul]
  gcongr
  exact sq_add_sq_le_norm_mul hc t

theorem continuous_kernel {c : ℝ} (hc : 0 < c) :
    Continuous fun t : ℝ => 1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
  apply Continuous.div continuous_const (by fun_prop)
  intro t
  exact mul_ne_zero (line_ne_zero hc t) (line_add_one_ne_zero hc t)

theorem integrable_kernel {c : ℝ} (hc : 0 < c) :
    MeasureTheory.Integrable fun t : ℝ => 1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
  have hc2 : 0 < c ^ 2 := by positivity
  refine MeasureTheory.Integrable.mono' (integrable_inv_one_add_sq.const_mul (max 1 (1 / c ^ 2)))
    (continuous_kernel hc).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  have hpos : 0 < c ^ 2 + t ^ 2 := by positivity
  have hK1 : (1 : ℝ) ≤ max 1 (1 / c ^ 2) := le_max_left _ _
  have hK2 : 1 / c ^ 2 ≤ max 1 (1 / c ^ 2) := le_max_right _ _
  have hK3 : 1 ≤ max 1 (1 / c ^ 2) * c ^ 2 := by
    calc (1 : ℝ) = 1 / c ^ 2 * c ^ 2 := by field_simp
      _ ≤ max 1 (1 / c ^ 2) * c ^ 2 := by gcongr
  refine (norm_kernel_le hc t).trans ?_
  have h1t : 0 < 1 + t ^ 2 := by positivity
  have hmain : 1 + t ^ 2 ≤ max 1 (1 / c ^ 2) * (c ^ 2 + t ^ 2) := by
    nlinarith [sq_nonneg t]
  rw [div_le_iff₀ hpos]
  calc (1 : ℝ) = (1 + t ^ 2) * (1 + t ^ 2)⁻¹ := (mul_inv_cancel₀ h1t.ne').symm
    _ ≤ (max 1 (1 / c ^ 2) * (c ^ 2 + t ^ 2)) * (1 + t ^ 2)⁻¹ := by gcongr
    _ = max 1 (1 / c ^ 2) * (1 + t ^ 2)⁻¹ * (c ^ 2 + t ^ 2) := by ring

theorem integrable_cpow_mul_kernel {c : ℝ} (hc : 0 < c) {y : ℝ} (hy : 0 < y) (a : ℂ) :
    MeasureTheory.Integrable fun t : ℝ =>
      (y : ℂ) ^ ((c : ℂ) + t * I + a) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hcont : Continuous fun t : ℝ => (y : ℂ) ^ ((c : ℂ) + t * I + a) :=
    Continuous.const_cpow (by fun_prop) (Or.inl hy0)
  have h := (integrable_kernel hc).bdd_mul (c := y ^ (c + a.re)) hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
      simp)
  refine h.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [mul_one_div]

theorem continuousOn_perronIntegrand {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x : ℝ}
    (hx : 0 < x) : ContinuousOn (perronIntegrand χ x) {s : ℂ | 1 < s.re} := by
  have hU : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hne1 : ∀ s ∈ {s : ℂ | 1 < s.re}, s ≠ 1 := by
    intro s hs h
    rw [h] at hs
    simp at hs
  have hL : DifferentiableOn ℂ χ.LFunction {s : ℂ | 1 < s.re} := fun s hs =>
    (DirichletCharacter.differentiableAt_LFunction χ s (Or.inl (hne1 s hs))).differentiableWithinAt
  have hL' : DifferentiableOn ℂ (deriv χ.LFunction) {s : ℂ | 1 < s.re} := hL.deriv hU
  have hnz : ∀ s ∈ {s : ℂ | 1 < s.re}, χ.LFunction s ≠ 0 := fun s hs =>
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr (hne1 s hs)) (le_of_lt hs)
  have hden : ∀ s ∈ {s : ℂ | 1 < s.re}, s * (s + 1) ≠ 0 := by
    intro s hs
    have hs' : 1 < s.re := hs
    refine mul_ne_zero ?_ ?_
    · intro h
      rw [h] at hs'
      simp at hs'
      linarith
    · intro h
      have := congrArg Complex.re h
      simp at this
      linarith
  have hcpow : ContinuousOn (fun s : ℂ => (x : ℂ) ^ (s + 1)) {s : ℂ | 1 < s.re} :=
    (Continuous.const_cpow (by fun_prop) (Or.inl hx0)).continuousOn
  have hid : ContinuousOn (fun s : ℂ => s * (s + 1)) {s : ℂ | 1 < s.re} := by fun_prop
  exact (((hL'.continuousOn.div hL.continuousOn hnz).neg).mul hcpow).div hid hden

end Perron

open Perron

theorem norm_logDeriv_LFunction_le_of_one_lt : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ), 1 < s.re →
      ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ (s.re - 1)⁻¹ + C := by
  obtain ⟨C, hC, hζ⟩ := triv_bound_zeta
  refine ⟨C + 1, by linarith, fun q _ χ s hs => ?_⟩
  have hσ : 1 < ((s.re : ℝ) : ℂ).re := by simpa using hs
  have hsumΛ : LSeriesSummable (fun n : ℕ => (vonMangoldt n : ℂ)) (s.re : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hσ
  have hsumχ := LSeriesSummable_twistLam χ hs

  have hterm : ∀ n : ℕ, LSeries.term (fun n : ℕ => (vonMangoldt n : ℂ)) (s.re : ℂ) n
      = ((‖LSeries.term (fun n : ℕ => (vonMangoldt n : ℂ)) (s.re : ℂ) n‖ : ℝ) : ℂ) := by
    intro n
    rw [LSeries.norm_term_eq, LSeries.term_def]
    split_ifs with h
    · simp
    · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [Complex.ofReal_re, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.ofReal_div,
        Complex.ofReal_cpow hn]
      simp
  have hreal : LSeries (fun n : ℕ => (vonMangoldt n : ℂ)) (s.re : ℂ)
      = ((∑' n : ℕ, ‖LSeries.term (fun n : ℕ => (vonMangoldt n : ℂ)) (s.re : ℂ) n‖ : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum, LSeries]
    exact tsum_congr hterm
  have h1 : ‖deriv χ.LFunction s / χ.LFunction s‖ = ‖LSeries (twistLam χ) s‖ := by
    rw [← neg_logDeriv_LFunction_eq_LSeries χ hs, norm_neg]
  have h2 : ‖LSeries (twistLam χ) s‖
      ≤ ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => (vonMangoldt n : ℂ)) (s.re : ℂ) n‖ := by
    rw [LSeries]
    refine (norm_tsum_le_tsum_norm hsumχ.norm).trans ?_
    exact Summable.tsum_le_tsum (norm_term_twistLam_le χ s) hsumχ.norm hsumΛ.norm
  have h3 : ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => (vonMangoldt n : ℂ)) (s.re : ℂ) n‖
      = ‖LSeries (fun n : ℕ => (vonMangoldt n : ℂ)) (s.re : ℂ)‖ := by
    rw [hreal, Complex.norm_real, Real.norm_of_nonneg]
    exact tsum_nonneg fun n => norm_nonneg _
  have h4 := hζ s.re 0 hs
  rw [show ((s.re : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I = (s.re : ℂ) by simp,
    ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hσ] at h4
  rw [h1]
  linarith

theorem integrable_perronIntegrand {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x c : ℝ}
    (hx : 0 < x) (hc : 1 < c) :
    MeasureTheory.Integrable (fun t : ℝ => perronIntegrand χ x ((c : ℂ) + t * I)) := by
  obtain ⟨C, hC, hbd⟩ := norm_logDeriv_LFunction_le_of_one_lt
  have hc0 : 0 < c := by linarith
  have hcont : Continuous fun t : ℝ => perronIntegrand χ x ((c : ℂ) + t * I) := by
    refine (continuousOn_perronIntegrand χ hx).comp_continuous (by fun_prop) fun t => ?_
    show 1 < ((c : ℂ) + t * I).re
    rw [re_line]
    exact hc
  refine MeasureTheory.Integrable.mono'
    ((integrable_kernel hc0).norm.const_mul (((c - 1)⁻¹ + C) * x ^ (c + 1)))
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  have h1 := hbd q χ ((c : ℂ) + t * I) (by rw [re_line]; exact hc)
  rw [re_line] at h1
  have hre : ((c : ℂ) + t * I + 1).re = c + 1 := by simp
  have hxc : 0 ≤ x ^ (c + 1) := Real.rpow_nonneg hx.le _
  unfold perronIntegrand
  rw [norm_div, norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx, hre, one_div, norm_inv,
    ← div_eq_mul_inv]
  gcongr

theorem psi1_eq_integral {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x c : ℝ}
    (hx : 0 < x) (hc : 1 < c) :
    psi1 χ x = (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, perronIntegrand χ x ((c : ℂ) + t * I) := by
  have hc0 : 0 < c := by linarith
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  set k : ℝ → ℂ := fun t =>
    (x : ℂ) ^ ((c : ℂ) + t * I + 1) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) with hk
  set F : ℕ → ℝ → ℂ := fun n t => LSeries.term (twistLam χ) ((c : ℂ) + t * I) n * k t with hF
  have hsum : LSeriesSummable (twistLam χ) (c : ℂ) := LSeriesSummable_twistLam χ (by simpa using hc)
  have hkint : MeasureTheory.Integrable k := integrable_cpow_mul_kernel hc0 hx 1

  have hP : ∀ t : ℝ, perronIntegrand χ x ((c : ℂ) + t * I) = ∑' n : ℕ, F n t := by
    intro t
    have hs : 1 < ((c : ℂ) + t * I).re := by rw [re_line]; exact hc
    simp only [hF]
    rw [tsum_mul_right]
    unfold perronIntegrand
    rw [neg_logDeriv_LFunction_eq_LSeries χ hs, mul_div_assoc]
    rfl
  have hnormterm : ∀ (n : ℕ) (t : ℝ),
      ‖LSeries.term (twistLam χ) ((c : ℂ) + t * I) n‖ = ‖LSeries.term (twistLam χ) (c : ℂ) n‖ := by
    intro n t
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq, re_line, Complex.ofReal_re]
  have hnorm : ∀ (n : ℕ) (t : ℝ), ‖F n t‖ = ‖LSeries.term (twistLam χ) (c : ℂ) n‖ * ‖k t‖ := by
    intro n t
    simp only [hF]
    rw [norm_mul, hnormterm]
  have hFint : ∀ n : ℕ, MeasureTheory.Integrable (F n) := by
    intro n
    have hcont : Continuous fun t : ℝ => LSeries.term (twistLam χ) ((c : ℂ) + t * I) n := by
      simp only [LSeries.term_def₀ (twistLam_zero χ)]
      exact continuous_const.mul (Continuous.const_cpow (by fun_prop)
        (Or.inr fun t => neg_ne_zero.mpr (line_ne_zero hc0 t)))
    exact hkint.bdd_mul (c := ‖LSeries.term (twistLam χ) (c : ℂ) n‖) hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => (hnormterm n t).le)
  have hFsum : Summable fun n : ℕ => ∫ t : ℝ, ‖F n t‖ := by
    simp_rw [hnorm, MeasureTheory.integral_const_mul]
    exact hsum.norm.mul_right _
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hFint hFsum

  have hint : ∀ n : ℕ, ∫ t : ℝ, F n t = (2 * Real.pi : ℂ) *
      (if n ∈ Finset.Icc 1 ⌊x⌋₊ then (vonMangoldt n : ℂ) * χ n * ((x : ℂ) - n) else 0) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hF]
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hy : 0 < x / n := div_pos hx hn0
      have hker := perron_kernel hc0 hy
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hFn : ∀ t : ℝ, F n t = (twistLam χ n * x) *
          (((x / n : ℝ) : ℂ) ^ ((c : ℂ) + t * I)
            / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))) := by
        intro t
        simp only [hF, hk]
        rw [LSeries.term_of_ne_zero hn.ne', Complex.cpow_add _ _ hx0, Complex.cpow_one,
          Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hx.le hn0.le, Complex.ofReal_natCast]
        ring
      have hval : ∫ t : ℝ, ((x / n : ℝ) : ℂ) ^ ((c : ℂ) + t * I)
            / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
          = (2 * Real.pi : ℂ) * ((max (1 - (x / n)⁻¹) 0 : ℝ) : ℂ) := by
        have h2pi : (2 * Real.pi : ℂ) * (1 / (2 * Real.pi)) = 1 := by field_simp
        rw [← hker, ← mul_assoc, h2pi, one_mul]
      simp_rw [hFn]
      rw [MeasureTheory.integral_const_mul, hval]
      split_ifs with hmem
      · have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp (Finset.mem_Icc.mp hmem).2
        have hmax : max (1 - (x / n)⁻¹) 0 = 1 - n / x := by
          rw [inv_div, max_eq_left]
          rw [sub_nonneg, div_le_one hx]
          exact hnx
        rw [hmax, twistLam_apply]
        push_cast
        field_simp
      · have hnx : x ≤ n := by
          by_contra h
          rw [not_le] at h
          exact hmem (Finset.mem_Icc.mpr ⟨hn, (Nat.le_floor_iff hx.le).mpr h.le⟩)
        have hmax : max (1 - (x / n)⁻¹) 0 = 0 := by
          rw [inv_div, max_eq_right]
          rw [sub_nonpos, one_le_div hx]
          exact hnx
        rw [hmax]
        simp
  rw [show (fun t : ℝ => perronIntegrand χ x ((c : ℂ) + t * I)) = fun t => ∑' n : ℕ, F n t
    from funext hP, ← hswap]
  simp_rw [hint]
  rw [tsum_mul_left, ← mul_assoc]
  have hpi : (1 / (2 * Real.pi) : ℂ) * (2 * Real.pi) = 1 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  rw [hpi, one_mul, tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊) (fun n hn => if_neg hn)]
  unfold psi1
  exact Finset.sum_congr rfl fun n hn => (if_pos hn).symm

end BHB.SW
end
end Src_BHB_SW_Perron

section Src_BHB_SW_Contour

open Complex

noncomputable section

namespace BHB.SW

theorem one_lt_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 < Real.log x := by
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

theorem rpow_perron_line {x c : ℝ} (hx : 1 < x) (hc : c = 1 + (Real.log x)⁻¹) :
    x ^ (c + 1) = Real.exp 1 * x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx
  rw [Real.rpow_def_of_pos hx0, hc]
  have e : Real.log x * (1 + (Real.log x)⁻¹ + 1) = 1 + ((2 : ℕ) : ℝ) * Real.log x := by
    field_simp
    push_cast
    ring
  rw [e, Real.exp_add, Real.exp_nat_mul, Real.exp_log hx0]

theorem sq_im_le_norm_mul (s : ℂ) : s.im ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
  have h1 : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  have h2 : |s.im| ≤ ‖s + 1‖ := by simpa using Complex.abs_im_le_norm (s + 1)
  calc s.im ^ 2 = |s.im| * |s.im| := by rw [← sq, sq_abs]
    _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)

theorem quarter_add_sq_le_norm_mul {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    1 / 4 + s.im ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
  have h1 : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h2 : ‖s + 1‖ ^ 2 = (s.re + 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
    ring
  have h3 : ‖s‖ ≤ ‖s + 1‖ := by
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, h1, h2]
    nlinarith
  calc 1 / 4 + s.im ^ 2 ≤ s.re ^ 2 + s.im ^ 2 := by nlinarith
    _ = ‖s‖ * ‖s‖ := by rw [← h1]; ring
    _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)

theorem norm_perronIntegrand_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x : ℝ}
    (hx : 0 < x) {s : ℂ} {M D : ℝ}
    (hM : ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ M) (hD : 0 < D) (hDs : D ≤ ‖s‖ * ‖s + 1‖) :
    ‖perronIntegrand χ x s‖ ≤ M * x ^ (s.re + 1) / D := by
  have hxp : 0 ≤ x ^ (s.re + 1) := Real.rpow_nonneg hx.le _
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hre : (s + 1).re = s.re + 1 := by simp
  unfold perronIntegrand
  rw [norm_div, norm_mul, norm_neg, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, hre]
  calc ‖deriv χ.LFunction s / χ.LFunction s‖ * x ^ (s.re + 1) / (‖s‖ * ‖s + 1‖)
      ≤ M * x ^ (s.re + 1) / (‖s‖ * ‖s + 1‖) := by
        apply div_le_div_of_nonneg_right _ (hD.le.trans hDs)
        exact mul_le_mul_of_nonneg_right hM hxp
    _ ≤ M * x ^ (s.re + 1) / D := div_le_div_of_nonneg_left (mul_nonneg hM0 hxp) hD hDs

theorem norm_setIntegral_Ioi_le {g : ℝ → ℂ} {K T : ℝ} (hT : 0 < T)
    (hg : ∀ t, T < t → ‖g t‖ ≤ K / t ^ 2) : ‖∫ t in Set.Ioi T, g t‖ ≤ K / T := by
  have hint : MeasureTheory.IntegrableOn (fun t : ℝ => K * t ^ (-2 : ℝ)) (Set.Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hT).const_mul K
  have hle : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioi T)), ‖g t‖ ≤ K * t ^ (-2 : ℝ) := by
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := hT.trans ht
    have h := hg t ht
    rw [Real.rpow_neg ht0.le, Real.rpow_two, ← div_eq_mul_inv]
    exact h
  calc ‖∫ t in Set.Ioi T, g t‖ ≤ ∫ t in Set.Ioi T, K * t ^ (-2 : ℝ) :=
        MeasureTheory.norm_integral_le_of_norm_le hint hle
    _ = K / T := by
        rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hT]
        have e : (-2 : ℝ) + 1 = -1 := by norm_num
        rw [e, Real.rpow_neg_one]
        field_simp

theorem differentiableOn_perronIntegrand {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {x : ℝ} (hx : 0 < x) {a b T : ℝ} (ha : 0 < a) (hab : a ≤ b) (hT : 0 ≤ T)
    (hL : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → |s.im| ≤ T → χ.LFunction s ≠ 0) :
    DifferentiableOn ℂ (perronIntegrand χ x) (Set.uIcc a b ×ℂ Set.uIcc (-T) T) := by
  intro s hs
  rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by linarith : -T ≤ T), Complex.mem_reProdIm] at hs
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hs
  have hL' : χ.LFunction s ≠ 0 := hL s h1 h2 (abs_le.mpr ⟨h3, h4⟩)
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at h1
    linarith
  have hs1 : s + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hdL : Differentiable ℂ χ.LFunction := DirichletCharacter.differentiable_LFunction hχ
  have hddL : DifferentiableAt ℂ (deriv χ.LFunction) s := hdL.deriv.differentiableAt
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hpow : DifferentiableAt ℂ (fun s : ℂ => (x : ℂ) ^ (s + 1)) s :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl hx0)
  have hden : DifferentiableAt ℂ (fun s : ℂ => s * (s + 1)) s := by fun_prop
  apply DifferentiableAt.differentiableWithinAt
  unfold perronIntegrand
  exact DifferentiableAt.div (DifferentiableAt.mul
    (DifferentiableAt.neg (DifferentiableAt.div hddL hdL.differentiableAt hL')) hpow) hden
    (mul_ne_zero hs0 hs1)

theorem norm_perron_tail_le : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (x T : ℝ), 3 ≤ x → 1 ≤ T →
      ‖(∫ t : ℝ, perronIntegrand χ x (((1 + (Real.log x)⁻¹ : ℝ) : ℂ) + t * I))
        - ∫ t in (-T)..T, perronIntegrand χ x (((1 + (Real.log x)⁻¹ : ℝ) : ℂ) + t * I)‖
        ≤ C * x ^ 2 * Real.log x / T := by
  obtain ⟨C, hC, hP2⟩ := norm_logDeriv_LFunction_le_of_one_lt
  refine ⟨2 * (Real.exp 1 * (1 + C)), by positivity, fun q _ χ x T hx hT => ?_⟩
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hlog1 : 1 < Real.log x := one_lt_log_of_three_le hx
  have hlog : 0 < Real.log x := by linarith
  have hT0 : 0 < T := by linarith
  set c : ℝ := 1 + (Real.log x)⁻¹ with hc_def
  have hc : 1 < c := by
    have : 0 < (Real.log x)⁻¹ := inv_pos.mpr hlog
    linarith
  set f : ℝ → ℂ := fun t => perronIntegrand χ x ((c : ℂ) + t * I) with hf
  have hint : MeasureTheory.Integrable f := integrable_perronIntegrand χ hx0 hc
  set K : ℝ := (Real.log x + C) * (Real.exp 1 * x ^ 2) with hK
  have hbound : ∀ t : ℝ, t ≠ 0 → ‖f t‖ ≤ K / t ^ 2 := by
    intro t ht
    have hre : ((c : ℂ) + t * I).re = c := by simp
    have him : ((c : ℂ) + t * I).im = t := by simp
    have hM : ‖deriv χ.LFunction ((c : ℂ) + t * I) / χ.LFunction ((c : ℂ) + t * I)‖
        ≤ Real.log x + C := by
      have h := hP2 q χ ((c : ℂ) + t * I) (by rw [hre]; exact hc)
      rw [hre] at h
      have e : (c - 1)⁻¹ = Real.log x := by
        rw [hc_def, add_sub_cancel_left, inv_inv]
      rwa [e] at h
    have hD : 0 < t ^ 2 := by positivity
    have hDs : t ^ 2 ≤ ‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I + 1‖ := by
      have h := sq_im_le_norm_mul ((c : ℂ) + t * I)
      rwa [him] at h
    have h := norm_perronIntegrand_le χ hx0 hM hD hDs
    rw [hre, rpow_perron_line hx1 hc_def] at h
    exact h
  have h1 := intervalIntegral.integral_Iic_sub_Iic (hint.integrableOn (s := Set.Iic (-T)))
    (hint.integrableOn (s := Set.Iic T))
  have h2 := intervalIntegral.integral_Iic_add_Ioi (hint.integrableOn (s := Set.Iic T))
    (hint.integrableOn (s := Set.Ioi T))
  have h3 : ∫ t in Set.Iic (-T), f t = ∫ t in Set.Ioi T, f (-t) := (integral_comp_neg_Ioi T f).symm
  have e : (∫ t : ℝ, f t) - ∫ t in (-T)..T, f t
      = (∫ t in Set.Ioi T, f (-t)) + ∫ t in Set.Ioi T, f t := by
    rw [← h1, ← h2, h3]
    ring
  have b1 : ‖∫ t in Set.Ioi T, f (-t)‖ ≤ K / T := norm_setIntegral_Ioi_le hT0 fun t ht => by
    have h := hbound (-t) (by linarith)
    rwa [neg_sq] at h
  have b2 : ‖∫ t in Set.Ioi T, f t‖ ≤ K / T :=
    norm_setIntegral_Ioi_le hT0 fun t ht => hbound t (by linarith)
  have hK2 : K ≤ Real.exp 1 * (1 + C) * x ^ 2 * Real.log x := by
    have h : Real.log x + C ≤ (1 + C) * Real.log x := by nlinarith
    calc K = (Real.log x + C) * (Real.exp 1 * x ^ 2) := hK
      _ ≤ ((1 + C) * Real.log x) * (Real.exp 1 * x ^ 2) :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = Real.exp 1 * (1 + C) * x ^ 2 * Real.log x := by ring
  rw [e]
  calc ‖(∫ t in Set.Ioi T, f (-t)) + ∫ t in Set.Ioi T, f t‖
      ≤ K / T + K / T := (norm_add_le _ _).trans (add_le_add b1 b2)
    _ = 2 * K / T := by ring
    _ ≤ 2 * (Real.exp 1 * (1 + C) * x ^ 2 * Real.log x) / T := by gcongr
    _ = 2 * (Real.exp 1 * (1 + C)) * x ^ 2 * Real.log x / T := by ring

theorem norm_perron_segment_le : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ (x W T M : ℝ), 3 ≤ x → 0 < W → W ≤ 1 / 2 → 1 ≤ T →
      0 ≤ M →
      (∀ s : ℂ, 1 - W ≤ s.re → s.re ≤ 2 → |s.im| ≤ T →
        χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ M) →
      ‖∫ t in (-T)..T, perronIntegrand χ x (((1 + (Real.log x)⁻¹ : ℝ) : ℂ) + t * I)‖
        ≤ C * x ^ 2 * (M / T ^ 2 + M * x ^ (-W)) := by
  refine ⟨3 * Real.exp 1 + 4 * Real.pi, by positivity,
    fun q _ χ hχ x W T M hx hW hW' hT hM hreg => ?_⟩
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hlog1 : 1 < Real.log x := one_lt_log_of_three_le hx
  have hlog : 0 < Real.log x := by linarith
  have hT0 : 0 < T := by linarith
  have hxW : 0 ≤ x ^ (-W) := Real.rpow_nonneg hx0.le _
  set c : ℝ := 1 + (Real.log x)⁻¹ with hc_def
  have hc1 : 1 < c := by
    have : 0 < (Real.log x)⁻¹ := inv_pos.mpr hlog
    linarith
  have hc2 : c ≤ 2 := by
    have : (Real.log x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlog1.le
    linarith
  have ha : 0 < 1 - W := by linarith
  have hac : 1 - W ≤ c := by linarith
  set f : ℂ → ℂ := perronIntegrand χ x with hf
  have H : DifferentiableOn ℂ f (Set.uIcc (1 - W) c ×ℂ Set.uIcc (-T) T) :=
    differentiableOn_perronIntegrand hχ hx0 ha hac hT0.le
      (fun s h1 h2 h3 => (hreg s h1 (h2.trans hc2) h3).1)

  have hrect : (∫ σ : ℝ in (1 - W)..c, f (σ + ((-T : ℝ) : ℂ) * I))
      - (∫ σ : ℝ in (1 - W)..c, f (σ + (T : ℂ) * I))
      + I • (∫ y : ℝ in (-T)..T, f ((c : ℂ) + y * I))
      - I • (∫ y : ℝ in (-T)..T, f (((1 - W : ℝ) : ℂ) + y * I)) = 0 :=
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨1 - W, -T⟩ ⟨c, T⟩ H

  set E : ℝ := M * (Real.exp 1 * x ^ 2) / T ^ 2 with hE
  have hE0 : 0 ≤ E := by positivity
  have hedge : ∀ σ τ : ℝ, 1 - W ≤ σ → σ ≤ c → |τ| = T → ‖f ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ E := by
    intro σ τ h1 h2 h3
    have hre : ((σ : ℂ) + τ * I).re = σ := by simp
    have him : ((σ : ℂ) + τ * I).im = τ := by simp
    have hMs := (hreg ((σ : ℂ) + τ * I) (by rw [hre]; exact h1) (by rw [hre]; linarith)
      (by rw [him, h3])).2
    have hDs : T ^ 2 ≤ ‖(σ : ℂ) + τ * I‖ * ‖(σ : ℂ) + τ * I + 1‖ := by
      have h := sq_im_le_norm_mul ((σ : ℂ) + τ * I)
      rwa [him, ← sq_abs, h3] at h
    have h := norm_perronIntegrand_le χ hx0 hMs (by positivity : 0 < T ^ 2) hDs
    rw [hre] at h
    refine h.trans ?_
    have hmono : x ^ (σ + 1) ≤ x ^ (c + 1) :=
      Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
    rw [rpow_perron_line hx1 hc_def] at hmono
    rw [hE]
    gcongr
  have hlen : |c - (1 - W)| ≤ 3 / 2 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hhor : ∀ τ : ℝ, |τ| = T →
      ‖∫ σ : ℝ in (1 - W)..c, f (σ + (τ : ℂ) * I)‖ ≤ E * (3 / 2) := by
    intro τ hτ
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 - W) (b := c) (C := E)
      (f := fun σ : ℝ => f (σ + (τ : ℂ) * I)) (fun σ hσ => by
        rw [Set.uIoc_of_le hac] at hσ
        exact hedge σ τ hσ.1.le hσ.2 hτ)
    exact h.trans (mul_le_mul_of_nonneg_left hlen hE0)
  have hA := hhor (-T) (by rw [abs_neg, abs_of_pos hT0])
  have hB := hhor T (abs_of_pos hT0)

  set P : ℝ := M * (x ^ 2 * x ^ (-W)) with hP
  have hP0 : 0 ≤ P := by positivity
  have hleft_pt : ∀ y : ℝ, |y| ≤ T →
      ‖f (((1 - W : ℝ) : ℂ) + y * I)‖ ≤ P * 4 * (1 + y ^ 2)⁻¹ := by
    intro y hy
    have hre : (((1 - W : ℝ) : ℂ) + y * I).re = 1 - W := by simp
    have him : (((1 - W : ℝ) : ℂ) + y * I).im = y := by simp
    have hMs := (hreg (((1 - W : ℝ) : ℂ) + y * I) (by rw [hre]) (by rw [hre]; linarith)
      (by rw [him]; exact hy)).2
    have hDs : 1 / 4 + y ^ 2 ≤ ‖((1 - W : ℝ) : ℂ) + y * I‖ * ‖((1 - W : ℝ) : ℂ) + y * I + 1‖ := by
      have h := quarter_add_sq_le_norm_mul (s := ((1 - W : ℝ) : ℂ) + y * I)
        (by rw [hre]; linarith)
      rwa [him] at h
    have h := norm_perronIntegrand_le χ hx0 hMs (by positivity : (0 : ℝ) < 1 / 4 + y ^ 2) hDs
    rw [hre] at h
    have hpow : x ^ (1 - W + 1) = x ^ 2 * x ^ (-W) := by
      rw [show 1 - W + 1 = (2 : ℝ) + -W by ring, Real.rpow_add hx0, Real.rpow_two]
    rw [hpow] at h
    refine h.trans ?_
    have h1y : 0 < 1 + y ^ 2 := by positivity
    have hq : 0 < 1 / 4 + y ^ 2 := by positivity
    rw [div_le_iff₀ hq]
    calc M * (x ^ 2 * x ^ (-W)) = P * ((1 + y ^ 2) * (1 + y ^ 2)⁻¹) := by
          rw [mul_inv_cancel₀ h1y.ne', mul_one]
      _ ≤ P * ((4 * (1 / 4 + y ^ 2)) * (1 + y ^ 2)⁻¹) := by
          gcongr
          nlinarith [sq_nonneg y]
      _ = P * 4 * (1 + y ^ 2)⁻¹ * (1 / 4 + y ^ 2) := by ring
  have hgint : MeasureTheory.Integrable (fun y : ℝ => P * 4 * (1 + y ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul (P * 4)
  have hL : ‖∫ y : ℝ in (-T)..T, f (((1 - W : ℝ) : ℂ) + y * I)‖ ≤ 4 * Real.pi * P := by
    have hTT : -T ≤ T := by linarith
    have h := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
      (f := fun y : ℝ => f (((1 - W : ℝ) : ℂ) + y * I))
      (g := fun y : ℝ => P * 4 * (1 + y ^ 2)⁻¹) hTT
      (Filter.Eventually.of_forall fun y hy => hleft_pt y (abs_le.mpr ⟨hy.1.le, hy.2⟩))
      hgint.intervalIntegrable
    refine h.trans ?_
    rw [intervalIntegral.integral_of_le hTT]
    have h0 : 0 ≤ᵐ[MeasureTheory.volume] fun y : ℝ => P * 4 * (1 + y ^ 2)⁻¹ :=
      Filter.Eventually.of_forall fun y => by
        have : 0 < 1 + y ^ 2 := by positivity
        show 0 ≤ P * 4 * (1 + y ^ 2)⁻¹
        positivity
    refine (MeasureTheory.setIntegral_le_integral hgint h0).trans ?_
    rw [MeasureTheory.integral_const_mul, integral_univ_inv_one_add_sq]
    exact le_of_eq (by ring)

  set J₀ : ℂ := ∫ y : ℝ in (-T)..T, f ((c : ℂ) + y * I) with hJ₀
  set A : ℂ := ∫ σ : ℝ in (1 - W)..c, f (σ + ((-T : ℝ) : ℂ) * I) with hAdef
  set B : ℂ := ∫ σ : ℝ in (1 - W)..c, f (σ + (T : ℂ) * I) with hBdef
  set L : ℂ := ∫ y : ℝ in (-T)..T, f (((1 - W : ℝ) : ℂ) + y * I) with hLdef
  have hJ : I • J₀ = I • L - A + B := by linear_combination hrect
  have hnorm : ‖J₀‖ = ‖I • J₀‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have hnormL : ‖I • L‖ = ‖L‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have hpi : 0 < Real.pi := Real.pi_pos
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have hMT : 0 ≤ M / T ^ 2 := by positivity
  have hMx : 0 ≤ M * x ^ (-W) := by positivity
  rw [hnorm, hJ]
  calc ‖I • L - A + B‖ ≤ ‖I • L‖ + ‖A‖ + ‖B‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ = ‖L‖ + ‖A‖ + ‖B‖ := by rw [hnormL]
    _ ≤ 4 * Real.pi * P + E * (3 / 2) + E * (3 / 2) := add_le_add (add_le_add hL hA) hB
    _ = 3 * Real.exp 1 * (x ^ 2 * (M / T ^ 2)) + 4 * Real.pi * (x ^ 2 * (M * x ^ (-W))) := by
        rw [hE, hP]
        ring
    _ ≤ (3 * Real.exp 1 + 4 * Real.pi) * (x ^ 2 * (M / T ^ 2))
        + (3 * Real.exp 1 + 4 * Real.pi) * (x ^ 2 * (M * x ^ (-W))) := by
        gcongr <;> linarith
    _ = (3 * Real.exp 1 + 4 * Real.pi) * x ^ 2 * (M / T ^ 2 + M * x ^ (-W)) := by ring

theorem norm_psi1_le_of_logDeriv_bound : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ (x W T M : ℝ), 3 ≤ x → 0 < W → W ≤ 1 / 2 → 1 ≤ T →
      0 ≤ M →
      (∀ s : ℂ, 1 - W ≤ s.re → s.re ≤ 2 → |s.im| ≤ T →
        χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ M) →
      ‖psi1 χ x‖ ≤ C * x ^ 2 * (Real.log x / T + M / T ^ 2 + M * x ^ (-W)) := by
  obtain ⟨C₁, hC₁, htail⟩ := norm_perron_tail_le
  obtain ⟨C₂, hC₂, hseg⟩ := norm_perron_segment_le
  refine ⟨C₁ + C₂, by positivity, fun q _ χ hχ x W T M hx hW hW' hT hM hreg => ?_⟩
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hc : 1 < 1 + (Real.log x)⁻¹ := by
    have : 0 < (Real.log x)⁻¹ := inv_pos.mpr hlog
    linarith
  have h1 := htail q χ x T hx hT
  have h2 := hseg q χ hχ x W T M hx hW hW' hT hM hreg
  rw [psi1_eq_integral χ hx0 hc]
  set J : ℂ := ∫ t : ℝ, perronIntegrand χ x (((1 + (Real.log x)⁻¹ : ℝ) : ℂ) + t * I) with hJ
  set J₀ : ℂ := ∫ t in (-T)..T, perronIntegrand χ x (((1 + (Real.log x)⁻¹ : ℝ) : ℂ) + t * I)
    with hJ₀
  have hJle : ‖J‖ ≤ C₁ * x ^ 2 * Real.log x / T + C₂ * x ^ 2 * (M / T ^ 2 + M * x ^ (-W)) := by
    calc ‖J‖ = ‖(J - J₀) + J₀‖ := by ring_nf
      _ ≤ ‖J - J₀‖ + ‖J₀‖ := norm_add_le _ _
      _ ≤ _ := add_le_add h1 h2
  have hpi : ‖(1 / (2 * Real.pi) : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have h3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h2' : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h2', div_le_one (by positivity)]
    linarith
  have hT0 : 0 < T := by linarith
  have hxW : 0 ≤ x ^ (-W) := Real.rpow_nonneg hx0.le _
  have hA : 0 ≤ Real.log x / T := by positivity
  have hB : 0 ≤ M / T ^ 2 + M * x ^ (-W) := by positivity
  calc ‖(1 / (2 * Real.pi) : ℂ) * J‖ = ‖(1 / (2 * Real.pi) : ℂ)‖ * ‖J‖ := norm_mul _ _
    _ ≤ 1 * ‖J‖ := by gcongr
    _ = ‖J‖ := one_mul _
    _ ≤ C₁ * x ^ 2 * Real.log x / T + C₂ * x ^ 2 * (M / T ^ 2 + M * x ^ (-W)) := hJle
    _ = C₁ * x ^ 2 * (Real.log x / T) + C₂ * x ^ 2 * (M / T ^ 2 + M * x ^ (-W)) := by ring
    _ ≤ (C₁ + C₂) * x ^ 2 * (Real.log x / T) + (C₁ + C₂) * x ^ 2 * (M / T ^ 2 + M * x ^ (-W)) := by
        gcongr <;> linarith
    _ = (C₁ + C₂) * x ^ 2 * (Real.log x / T + M / T ^ 2 + M * x ^ (-W)) := by ring

end BHB.SW
end
end Src_BHB_SW_Contour

section Src_BHB_SW_Range

open Complex

noncomputable section

namespace BHB.SW

theorem ell_le_in_range {A B : ℝ} (hB : 0 < B) {x : ℝ} (hx : 16 ≤ x) {q : ℕ}
    [NeZero q] (hq : (q : ℝ) ≤ Real.log x ^ A) {t : ℝ} (ht : |t| ≤ Real.log x ^ B) :
    ell q t ≤ (A + B + 2) * Real.log (Real.log x) := by
  set L := Real.log x with hL
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hL2 : 2 ≤ L := by
    have h16 : Real.log 16 ≤ L := Real.log_le_log (by norm_num) hx
    have e : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      push_cast
      ring
    linarith
  have hL0 : 0 < L := by linarith
  have hLB : 1 ≤ L ^ B := Real.one_le_rpow (by linarith) hB.le
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL0 A
  have hq0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hbound : (q : ℝ) * (|t| + 2) ≤ L ^ (A + B + 2) := by
    have e : L ^ (A + B + 2) = L ^ A * (L ^ B * L ^ 2) := by
      rw [Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_two]
      ring
    rw [e]
    have h4 : (4 : ℝ) ≤ L ^ 2 := by nlinarith
    have h5 : L ^ B * 4 ≤ L ^ B * L ^ 2 := mul_le_mul_of_nonneg_left h4 (by linarith)
    have h1 : |t| + 2 ≤ L ^ B * L ^ 2 := by linarith
    have h0 : 0 ≤ |t| + 2 := by positivity
    exact mul_le_mul hq h1 h0 hLA.le
  unfold ell
  calc Real.log ((q : ℝ) * (|t| + 2)) ≤ Real.log (L ^ (A + B + 2)) :=
        Real.log_le_log (by positivity) hbound
    _ = (A + B + 2) * Real.log L := Real.log_rpow hL0 _

open Asymptotics in

theorem eventually_range_ineq (D θ : ℝ) (hθ : 0 < θ) (k : ℕ) : ∃ x₀ : ℝ, 16 ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → D * Real.log (Real.log x) ^ k ≤ Real.log x ^ θ := by
  have hD : (0 : ℝ) < 1 / (|D| + 1) := by positivity
  have ho : (fun x : ℝ => Real.log (Real.log x) ^ (k : ℝ)) =o[Filter.atTop]
      fun x : ℝ => Real.log x ^ θ :=
    (isLittleO_log_rpow_rpow_atTop (k : ℝ) hθ).comp_tendsto Real.tendsto_log_atTop
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp (ho.bound hD)
  refine ⟨max x₁ 16, le_max_right _ _, fun x hx => ?_⟩
  have hx16 : 16 ≤ x := le_trans (le_max_right _ _) hx
  have hb := hx₁ x (le_trans (le_max_left _ _) hx)
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hP : 0 < Real.log x ^ θ := Real.rpow_pos_of_pos hL θ
  rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hP] at hb
  calc D * Real.log (Real.log x) ^ k ≤ |D * Real.log (Real.log x) ^ k| := le_abs_self _
    _ = |D| * |Real.log (Real.log x) ^ k| := abs_mul _ _
    _ ≤ |D| * (1 / (|D| + 1) * Real.log x ^ θ) := by gcongr
    _ = |D| / (|D| + 1) * Real.log x ^ θ := by ring
    _ ≤ 1 * Real.log x ^ θ := by
        gcongr
        rw [div_le_one (by positivity)]
        linarith
    _ = Real.log x ^ θ := one_mul _

theorem logDeriv_bound_in_range (A B : ℝ) (hA : 0 < A) (hB : 0 < B) : ∃ x₀ : ℝ, 16 ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ s : ℂ,
        1 - Real.log x ^ (-(1 / 2 : ℝ)) ≤ s.re → s.re ≤ 2 → |s.im| ≤ Real.log x ^ B →
          χ.LFunction s ≠ 0 ∧
            ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ Real.log x ^ (1 / 2 : ℝ) := by
  obtain ⟨cS, hcS, hsiegel⟩ := siegel (1 / (8 * A)) (by positivity)
  obtain ⟨c, C, hc, hc1, hC, hR3⟩ := logDeriv_LFunction_bound
  have hm0 : 0 < min 1 cS := lt_min one_pos hcS
  have hm1 : min 1 cS ≤ 1 := min_le_left _ _
  have hmS : min 1 cS ≤ cS := min_le_right _ _
  generalize min 1 cS = m at hm0 hm1 hmS
  have hAB : 0 < A + B + 2 := by linarith
  obtain ⟨x₁, hx₁, h1⟩ :=
    eventually_range_ineq ((A + B + 2) ^ 12 / (c * m)) (3 / 8) (by norm_num) 12
  obtain ⟨x₂, hx₂, h2⟩ :=
    eventually_range_ineq (C * (A + B + 2) ^ 12 / m) (3 / 8) (by norm_num) 12
  refine ⟨max x₁ x₂, le_trans hx₁ (le_max_left _ _), ?_⟩
  intro x hx q _ hq χ hχ s hs hs2 hst
  have hxx₁ : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hxx₂ : x₂ ≤ x := le_trans (le_max_right _ _) hx
  have hx16 : 16 ≤ x := le_trans hx₁ hxx₁
  have h1' := h1 x hxx₁
  have h2' := h2 x hxx₂
  have hℓle := ell_le_in_range (A := A) hB hx16 hq hst
  have hℓ1 : 1 < ell q s.im := one_lt_ell hχ s.im
  have hR : ∀ η : ℝ, 0 < η → η ≤ 1 → (χ ^ 2 = 1 → η ≤ ‖χ.LFunction 1‖) →
      1 - c * η / ell q s.im ^ 12 ≤ s.re → s.re ≤ 2 →
        χ.LFunction s ≠ 0 ∧
          ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ C * ell q s.im ^ 12 / η :=
    fun η h0 h1 hr => hR3 q χ hχ η h0 h1 hr s
  have hL2 : 2 ≤ Real.log x := by
    have h16 : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) hx16
    have e : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      push_cast
      ring
    have := Real.log_two_gt_d9
    linarith
  generalize Real.log x = L at *
  generalize ell q s.im = ℓ at *
  have hL0 : 0 < L := by linarith
  have hLL : 0 < Real.log L := Real.log_pos (by linarith)
  have hℓ0 : 0 < ℓ := by linarith
  have hpow12 : ℓ ^ 12 ≤ ((A + B + 2) * Real.log L) ^ 12 := pow_le_pow_left₀ hℓ0.le hℓle 12
  rw [mul_pow] at hpow12
  have hP8 : 0 < L ^ (-(1 / 8 : ℝ)) := Real.rpow_pos_of_pos hL0 _
  have hP8le : L ^ (-(1 / 8 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hP38 : 0 < L ^ (3 / 8 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hP18 : 0 < L ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hPm12 : 0 < L ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hL0 _
  have e12 : L ^ (-(1 / 2 : ℝ)) * L ^ (3 / 8 : ℝ) = L ^ (-(1 / 8 : ℝ)) := by
    rw [← Real.rpow_add hL0]
    norm_num
  have e12' : L ^ (3 / 8 : ℝ) * L ^ (1 / 8 : ℝ) = L ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hL0]
    norm_num
  have e8 : L ^ (-(1 / 8 : ℝ)) * L ^ (1 / 8 : ℝ) = 1 := by
    rw [← Real.rpow_add hL0]
    norm_num
  have hη0 : 0 < m * L ^ (-(1 / 8 : ℝ)) := by positivity
  have hη1 : m * L ^ (-(1 / 8 : ℝ)) ≤ 1 := by
    calc m * L ^ (-(1 / 8 : ℝ)) ≤ 1 * 1 := mul_le_mul hm1 hP8le hP8.le zero_le_one
      _ = 1 := one_mul 1
  have hreal : χ ^ 2 = 1 → m * L ^ (-(1 / 8 : ℝ)) ≤ ‖χ.LFunction 1‖ := by
    intro hsq
    have hS := hsiegel q χ hχ hsq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
    have hε : 0 < 1 / (8 * A) := by positivity
    have hle : L ^ (-(1 / 8 : ℝ)) ≤ (q : ℝ) ^ (-(1 / (8 * A))) := by
      calc L ^ (-(1 / 8 : ℝ)) = (L ^ A) ^ (-(1 / (8 * A))) := by
            rw [← Real.rpow_mul hL0.le]
            congr 1
            field_simp
        _ ≤ (q : ℝ) ^ (-(1 / (8 * A))) := Real.rpow_le_rpow_of_nonpos hq0 hq (by linarith)
    calc m * L ^ (-(1 / 8 : ℝ)) ≤ cS * (q : ℝ) ^ (-(1 / (8 * A))) :=
          mul_le_mul hmS hle hP8.le hcS.le
      _ ≤ ‖χ.LFunction 1‖ := hS
  have hcm : 0 < c * m := by positivity
  have h1'' : (A + B + 2) ^ 12 * Real.log L ^ 12 ≤ c * m * L ^ (3 / 8 : ℝ) := by
    calc (A + B + 2) ^ 12 * Real.log L ^ 12
        = c * m * ((A + B + 2) ^ 12 / (c * m) * Real.log L ^ 12) := by field_simp
      _ ≤ c * m * L ^ (3 / 8 : ℝ) := by gcongr
  have h2'' : C * ((A + B + 2) ^ 12 * Real.log L ^ 12) ≤ m * L ^ (3 / 8 : ℝ) := by
    calc C * ((A + B + 2) ^ 12 * Real.log L ^ 12)
        = m * (C * (A + B + 2) ^ 12 / m * Real.log L ^ 12) := by field_simp
      _ ≤ m * L ^ (3 / 8 : ℝ) := by gcongr
  have hregion : 1 - c * (m * L ^ (-(1 / 8 : ℝ))) / ℓ ^ 12 ≤ s.re := by
    have hkey : L ^ (-(1 / 2 : ℝ)) ≤ c * (m * L ^ (-(1 / 8 : ℝ))) / ℓ ^ 12 := by
      rw [le_div_iff₀ (by positivity)]
      calc L ^ (-(1 / 2 : ℝ)) * ℓ ^ 12
          ≤ L ^ (-(1 / 2 : ℝ)) * ((A + B + 2) ^ 12 * Real.log L ^ 12) := by gcongr
        _ ≤ L ^ (-(1 / 2 : ℝ)) * (c * m * L ^ (3 / 8 : ℝ)) := by gcongr
        _ = c * m * (L ^ (-(1 / 2 : ℝ)) * L ^ (3 / 8 : ℝ)) := by ring
        _ = c * (m * L ^ (-(1 / 8 : ℝ))) := by rw [e12]; ring
    linarith
  obtain ⟨hne, hbd⟩ := hR (m * L ^ (-(1 / 8 : ℝ))) hη0 hη1 hreal hregion hs2
  refine ⟨hne, le_trans hbd ?_⟩
  rw [div_le_iff₀ hη0]
  calc C * ℓ ^ 12 ≤ C * ((A + B + 2) ^ 12 * Real.log L ^ 12) := by gcongr
    _ ≤ m * L ^ (3 / 8 : ℝ) := h2''
    _ = m * L ^ (3 / 8 : ℝ) * (L ^ (-(1 / 8 : ℝ)) * L ^ (1 / 8 : ℝ)) := by rw [e8, mul_one]
    _ = L ^ (3 / 8 : ℝ) * L ^ (1 / 8 : ℝ) * (m * L ^ (-(1 / 8 : ℝ))) := by ring
    _ = L ^ (1 / 2 : ℝ) * (m * L ^ (-(1 / 8 : ℝ))) := by rw [e12']

theorem eventually_contour_ineq (K : ℝ) (hK : 0 < K) : ∃ x₀ : ℝ, 16 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    Real.log x ^ (1 / 2 : ℝ) * x ^ (-(Real.log x ^ (-(1 / 2 : ℝ)))) ≤ Real.log x ^ (-K) := by

  have _ := hK

  have ht : Filter.Tendsto (fun u : ℝ => u ^ (2 * K + 1) * Real.exp (-1 * u)) Filter.atTop
      (nhds 0) := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * K + 1) 1 one_pos
  have hu : Filter.Tendsto (fun x : ℝ => Real.log x ^ (1 / 2 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp Real.tendsto_log_atTop
  have hev := (ht.comp hu).eventually (eventually_le_nhds (zero_lt_one' ℝ))
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max x₁ 16, le_max_right _ _, fun x hx => ?_⟩
  have hx16 : 16 ≤ x := le_trans (le_max_right _ _) hx
  have hb := hx₁ x (le_trans (le_max_left _ _) hx)
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  simp only [Function.comp_apply] at hb

  have e1 : x ^ (-(Real.log x ^ (-(1 / 2 : ℝ)))) = Real.exp (-1 * Real.log x ^ (1 / 2 : ℝ)) := by
    rw [Real.rpow_def_of_pos hx0]
    congr 1
    have h : Real.log x * Real.log x ^ (-(1 / 2 : ℝ)) = Real.log x ^ (1 / 2 : ℝ) := by
      nth_rewrite 1 [← Real.rpow_one (Real.log x)]
      rw [← Real.rpow_add hL]
      norm_num
    linarith
  generalize Real.log x = L at *
  have e2 : (L ^ (1 / 2 : ℝ)) ^ (2 * K + 1) = L ^ (K + 1 / 2) := by
    rw [← Real.rpow_mul hL.le]
    congr 1
    ring
  have e3 : L ^ (1 / 2 : ℝ) = L ^ (-K) * L ^ (K + 1 / 2) := by
    rw [← Real.rpow_add hL]
    congr 1
    ring
  have hP : 0 ≤ L ^ (-K) := (Real.rpow_pos_of_pos hL _).le
  rw [e1]
  calc L ^ (1 / 2 : ℝ) * Real.exp (-1 * L ^ (1 / 2 : ℝ))
      = L ^ (-K) * ((L ^ (1 / 2 : ℝ)) ^ (2 * K + 1) * Real.exp (-1 * L ^ (1 / 2 : ℝ))) := by
        rw [e2]
        nth_rewrite 1 [e3]
        ring
    _ ≤ L ^ (-K) * 1 := mul_le_mul_of_nonneg_left hb hP
    _ = L ^ (-K) := mul_one _

theorem norm_psi1_le (A K : ℝ) (hA : 0 < A) (hK : 0 < K) : ∃ C x₀ : ℝ, 0 < C ∧ 16 ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖psi1 χ x‖ ≤ C * x ^ 2 / Real.log x ^ K := by
  obtain ⟨x₁, hx₁, hreg⟩ := logDeriv_bound_in_range A (K + 1) hA (by linarith)
  obtain ⟨x₂, hx₂, hcont⟩ := eventually_contour_ineq K hK
  obtain ⟨C, hC, hK4⟩ := norm_psi1_le_of_logDeriv_bound
  refine ⟨3 * C, max (max x₁ x₂) (Real.exp 4), by positivity,
    le_trans hx₁ (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro x hx q _ hq χ hχ
  have hxx₁ : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxx₂ : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 4 ≤ x := le_trans (le_max_right _ _) hx
  have hx16 : 16 ≤ x := le_trans hx₁ hxx₁
  have hx0 : 0 < x := by linarith
  have hL4 : 4 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 4) hxe
    rwa [Real.log_exp] at this
  have hreg' := hreg x hxx₁ q hq χ hχ
  have hcont' := hcont x hxx₂
  set L := Real.log x with hL
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hW0 : 0 < L ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hL0 _
  have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by rw [Real.rpow_two]; norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hW : L ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
    calc L ^ (-(1 / 2 : ℝ)) ≤ (4 : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hL4 (by norm_num)
      _ = 1 / 2 := by rw [Real.rpow_neg (by norm_num), h4]; norm_num
  have hT : 1 ≤ L ^ (K + 1) := Real.one_le_rpow hL1 (by linarith)
  have hM : 0 ≤ L ^ (1 / 2 : ℝ) := (Real.rpow_pos_of_pos hL0 _).le
  have h := hK4 q χ hχ x (L ^ (-(1 / 2 : ℝ))) (L ^ (K + 1)) (L ^ (1 / 2 : ℝ)) (by linarith) hW0
    hW hT hM hreg'
  have hLK : 0 < L ^ K := Real.rpow_pos_of_pos hL0 K
  have t1 : L / L ^ (K + 1) = L ^ (-K) := by
    rw [Real.rpow_add hL0, Real.rpow_one, Real.rpow_neg hL0.le]
    field_simp
  have t2 : L ^ (1 / 2 : ℝ) / (L ^ (K + 1)) ^ 2 ≤ L ^ (-K) := by
    rw [← Real.rpow_natCast (L ^ (K + 1)) 2, ← Real.rpow_mul hL0.le, ← Real.rpow_sub hL0]
    apply Real.rpow_le_rpow_of_exponent_le hL1
    push_cast
    linarith
  have hx2 : 0 ≤ C * x ^ 2 := by positivity
  calc ‖psi1 χ x‖ ≤ C * x ^ 2 * (L / L ^ (K + 1) + L ^ (1 / 2 : ℝ) / (L ^ (K + 1)) ^ 2
        + L ^ (1 / 2 : ℝ) * x ^ (-(L ^ (-(1 / 2 : ℝ))))) := h
    _ ≤ C * x ^ 2 * (L ^ (-K) + L ^ (-K) + L ^ (-K)) := by
        rw [t1]
        gcongr
    _ = 3 * C * x ^ 2 / L ^ K := by
        rw [Real.rpow_neg hL0.le]
        field_simp
        ring

end BHB.SW
end
end Src_BHB_SW_Range

section Src_BHB_SW_Main

open Complex
open ArithmeticFunction (vonMangoldt)

noncomputable section

namespace BHB.SW

theorem psi_mul_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    psi χ x * h = psi1 χ (x + h) - psi1 χ x
      - ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, (vonMangoldt n : ℂ) * χ n * (((x + h : ℝ) : ℂ) - n) := by
  unfold psi psi1
  have hfl : ⌊x⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_le_floor (by linarith)
  have e1 : ∀ M : ℕ, Finset.Icc 1 M = Finset.Ioc 0 M := fun M => by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [e1, e1, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hfl]
  have h1 : ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n * (((x + h : ℝ) : ℂ) - n)
      = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n * ((x : ℂ) - n)
        + (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n) * h := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    push_cast
    ring
  rw [h1]
  ring

theorem norm_short_sum_le {q : ℕ} (χ : DirichletCharacter ℂ q) {x h : ℝ} (hx : 1 ≤ x)
    (hh : 0 ≤ h) :
    ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, (vonMangoldt n : ℂ) * χ n * (((x + h : ℝ) : ℂ) - n)‖
      ≤ h * (h + 1) * Real.log (x + h) := by
  have hxh : 0 ≤ x + h := by linarith
  have hlog : 0 ≤ Real.log (x + h) := Real.log_nonneg (by linarith)
  have hterm : ∀ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊,
      ‖(vonMangoldt n : ℂ) * χ n * (((x + h : ℝ) : ℂ) - n)‖ ≤ Real.log (x + h) * h := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have hn1 : x < n := Nat.lt_of_floor_lt hn.1
    have hn2 : (n : ℝ) ≤ x + h := le_trans (by exact_mod_cast hn.2) (Nat.floor_le hxh)
    have hnpos : (0 : ℝ) < n := by linarith
    have hΛ : ‖(vonMangoldt n : ℂ)‖ ≤ Real.log (x + h) := by
      rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hnpos hn2)
    have hχ : ‖χ n‖ ≤ 1 := χ.norm_le_one _
    have hd : ‖(((x + h : ℝ) : ℂ) - n)‖ ≤ h := by
      have : (((x + h : ℝ) : ℂ) - n) = ((x + h - n : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    calc ‖(vonMangoldt n : ℂ) * χ n * (((x + h : ℝ) : ℂ) - n)‖
        = ‖(vonMangoldt n : ℂ)‖ * ‖χ n‖ * ‖(((x + h : ℝ) : ℂ) - n)‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ Real.log (x + h) * 1 * h := by gcongr
      _ = Real.log (x + h) * h := by ring
  have hcard : ((Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊).card : ℝ) ≤ h + 1 := by
    rw [Nat.card_Ioc]
    have hfl : ⌊x⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_le_floor (by linarith)
    rw [Nat.cast_sub hfl]
    have h1 : (⌊x + h⌋₊ : ℝ) ≤ x + h := Nat.floor_le hxh
    have h2 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
    linarith
  calc ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, (vonMangoldt n : ℂ) * χ n * (((x + h : ℝ) : ℂ) - n)‖
      ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊,
          ‖(vonMangoldt n : ℂ) * χ n * (((x + h : ℝ) : ℂ) - n)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, Real.log (x + h) * h := Finset.sum_le_sum hterm
    _ = (Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊).card * (Real.log (x + h) * h) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (h + 1) * (Real.log (x + h) * h) := by gcongr
    _ = h * (h + 1) * Real.log (x + h) := by ring

theorem norm_psi_le_of_psi1 {q : ℕ} (χ : DirichletCharacter ℂ q) {x h : ℝ} (hx : 1 ≤ x)
    (hh : 0 < h) :
    ‖psi χ x‖ ≤ (‖psi1 χ (x + h)‖ + ‖psi1 χ x‖) / h + (h + 1) * Real.log (x + h) := by
  have h1 := psi_mul_eq χ x hh.le
  have h2 := norm_short_sum_le χ hx hh.le
  set S : ℂ := ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊,
    (vonMangoldt n : ℂ) * χ n * (((x + h : ℝ) : ℂ) - n) with hS
  have h3 : ‖psi χ x‖ * h = ‖psi χ x * h‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
  have h4 : ‖psi χ x‖ * h ≤ ‖psi1 χ (x + h)‖ + ‖psi1 χ x‖ + h * (h + 1) * Real.log (x + h) := by
    rw [h3, h1]
    calc ‖psi1 χ (x + h) - psi1 χ x - S‖ ≤ ‖psi1 χ (x + h) - psi1 χ x‖ + ‖S‖ := norm_sub_le _ _
      _ ≤ ‖psi1 χ (x + h)‖ + ‖psi1 χ x‖ + h * (h + 1) * Real.log (x + h) :=
        add_le_add (norm_sub_le _ _) h2
  rw [show (‖psi1 χ (x + h)‖ + ‖psi1 χ x‖) / h + (h + 1) * Real.log (x + h)
      = (‖psi1 χ (x + h)‖ + ‖psi1 χ x‖ + h * (h + 1) * Real.log (x + h)) / h by
    field_simp]
  rw [le_div_iff₀ hh]
  exact h4

theorem norm_psi_le_trivial {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 0 ≤ x) :
    ‖psi χ x‖ ≤ (Real.log 4 + 4) * x := by
  unfold psi
  calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖(vonMangoldt n : ℂ) * χ n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, vonMangoldt n := by
        apply Finset.sum_le_sum
        intro n _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
    _ ≤ ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (Nat.zero_le 1))
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Chebyshev.psi x := (Chebyshev.psi_eq_sum_Icc x).symm
    _ ≤ (Real.log 4 + 4) * x := Chebyshev.psi_le_const_mul_self hx

theorem eventually_log_rpow_le (a : ℝ) : ∃ x₀ : ℝ, 16 ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → 2 * Real.log x ^ a ≤ x := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := ⌈a⌉₊)).bound (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp h
  refine ⟨max x₁ 16, le_max_right _ _, fun x hx => ?_⟩
  have hx16 : 16 ≤ x := le_trans (le_max_right _ _) hx
  have hb := hx₁ x (le_trans (le_max_left _ _) hx)
  have hL1 : 1 ≤ Real.log x := by
    have h16 : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) hx16
    have e : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      push_cast
      ring
    have := Real.log_two_gt_d9
    linarith
  have hle : Real.log x ^ a ≤ Real.log x ^ (⌈a⌉₊ : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (Nat.le_ceil a)
  simp only [id, Real.norm_eq_abs] at hb
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by linarith)] at hb
  linarith

theorem siegelWalfisz_large (A : ℝ) (hA : 0 < A) : ∃ C x₀ : ℝ, 0 < C ∧ 16 ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖psi χ x‖ ≤ C * x / Real.log x ^ A := by
  obtain ⟨C, x₁, hC, hx₁, hpsi1⟩ := norm_psi1_le A (2 * A + 1) hA (by linarith)
  obtain ⟨x₂, hx₂, hbig⟩ := eventually_log_rpow_le (A + 1)
  refine ⟨5 * C + 3, max x₁ x₂, by positivity, le_trans hx₁ (le_max_left _ _), ?_⟩
  intro x hx q _ hq χ hχ
  have hxx₁ : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hxx₂ : x₂ ≤ x := le_trans (le_max_right _ _) hx
  have hx16 : 16 ≤ x := le_trans hx₁ hxx₁
  have hx0 : 0 < x := by linarith
  have hbig' := hbig x hxx₂
  have e1 := hpsi1 x hxx₁ q hq χ hχ
  have hL1 : 1 ≤ Real.log x := by
    have h16 : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) hx16
    have e : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      push_cast
      ring
    have := Real.log_two_gt_d9
    linarith
  set L := Real.log x with hL
  have hL0 : 0 < L := by linarith
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL0 A
  have hLA1 : 0 < L ^ (A + 1) := Real.rpow_pos_of_pos hL0 _
  have hLA1' : 1 ≤ L ^ (A + 1) := Real.one_le_rpow hL1 (by linarith)
  have hsplit : L ^ (A + 1) = L ^ A * L := by rw [Real.rpow_add hL0, Real.rpow_one]
  have hsplit2 : L ^ (2 * A + 1) = L ^ A * (L ^ A * L) := by
    rw [show (2 * A + 1) = A + (A + 1) by ring, Real.rpow_add hL0, hsplit]
  set h : ℝ := x / L ^ (A + 1) with hh
  have hh0 : 0 < h := by positivity
  have hhx : h ≤ x := by
    rw [hh]
    exact div_le_self hx0.le hLA1'
  have hlogmono : L ≤ Real.log (x + h) := Real.log_le_log hx0 (by linarith)
  have hq' : (q : ℝ) ≤ Real.log (x + h) ^ A :=
    le_trans hq (Real.rpow_le_rpow hL0.le hlogmono hA.le)
  have e2 := hpsi1 (x + h) (by linarith) q hq' χ hχ
  have hK : 0 < L ^ (2 * A + 1) := Real.rpow_pos_of_pos hL0 _
  have hKmono : L ^ (2 * A + 1) ≤ Real.log (x + h) ^ (2 * A + 1) :=
    Real.rpow_le_rpow hL0.le hlogmono (by linarith)
  have e2' : ‖psi1 χ (x + h)‖ ≤ 4 * C * x ^ 2 / L ^ (2 * A + 1) := by
    calc ‖psi1 χ (x + h)‖ ≤ C * (x + h) ^ 2 / Real.log (x + h) ^ (2 * A + 1) := e2
      _ ≤ C * (2 * x) ^ 2 / L ^ (2 * A + 1) := by
          gcongr
          linarith
      _ = 4 * C * x ^ 2 / L ^ (2 * A + 1) := by ring
  have e3 := norm_psi_le_of_psi1 χ (by linarith : (1 : ℝ) ≤ x) hh0
  have hlog2x : Real.log (x + h) ≤ 2 * L := by
    calc Real.log (x + h) ≤ Real.log (x * x) := Real.log_le_log (by linarith) (by nlinarith)
      _ = 2 * L := by
          rw [Real.log_mul hx0.ne' hx0.ne']
          ring
  have key1 : (‖psi1 χ (x + h)‖ + ‖psi1 χ x‖) / h ≤ 5 * C * x / L ^ A := by
    calc (‖psi1 χ (x + h)‖ + ‖psi1 χ x‖) / h
        ≤ (4 * C * x ^ 2 / L ^ (2 * A + 1) + C * x ^ 2 / L ^ (2 * A + 1)) / h := by
          gcongr
      _ = 5 * C * x / L ^ A := by
          rw [hh, hsplit2, hsplit]
          field_simp
          ring
  have key2 : (h + 1) * Real.log (x + h) ≤ 3 * x / L ^ A := by
    have hhL : h * L = x / L ^ A := by
      rw [hh, hsplit]
      field_simp
    have h2L : 2 * L ≤ x / L ^ A := by
      rw [le_div_iff₀ hLA]
      calc 2 * L * L ^ A = 2 * L ^ (A + 1) := by rw [hsplit]; ring
        _ ≤ x := hbig'
    calc (h + 1) * Real.log (x + h) ≤ (h + 1) * (2 * L) := by gcongr
      _ = 2 * (h * L) + 2 * L := by ring
      _ = 2 * (x / L ^ A) + 2 * L := by rw [hhL]
      _ ≤ 2 * (x / L ^ A) + x / L ^ A := by linarith
      _ = 3 * x / L ^ A := by ring
  calc ‖psi χ x‖ ≤ (‖psi1 χ (x + h)‖ + ‖psi1 χ x‖) / h + (h + 1) * Real.log (x + h) := e3
    _ ≤ 5 * C * x / L ^ A + 3 * x / L ^ A := add_le_add key1 key2
    _ = (5 * C + 3) * x / L ^ A := by ring

end BHB.SW

theorem BHB.siegelWalfisz (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n‖ ≤ C * x / Real.log x ^ A := by
  obtain ⟨C₁, x₀, hC₁, hx₀, hlarge⟩ := BHB.SW.siegelWalfisz_large A hA
  have hlogx₀ : 0 < Real.log x₀ := Real.log_pos (by linarith)
  have hC₂ : 0 < (Real.log 4 + 4) * Real.log x₀ ^ A := by
    have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have := Real.rpow_pos_of_pos hlogx₀ A
    positivity
  refine ⟨max C₁ ((Real.log 4 + 4) * Real.log x₀ ^ A), lt_max_of_lt_left hC₁, ?_⟩
  intro x hx q hq hqx χ hχ
  have : NeZero q := ⟨hq.ne'⟩
  change ‖BHB.SW.psi χ x‖ ≤ _
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hpow : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hlogx A
  rcases le_or_gt x₀ x with h | h
  · calc ‖BHB.SW.psi χ x‖ ≤ C₁ * x / Real.log x ^ A := hlarge x h q hqx χ hχ
      _ ≤ max C₁ ((Real.log 4 + 4) * Real.log x₀ ^ A) * x / Real.log x ^ A := by
        gcongr
        exact le_max_left _ _
  · have h1 := BHB.SW.norm_psi_le_trivial χ hx0.le
    have h2 : Real.log x ^ A ≤ Real.log x₀ ^ A :=
      Real.rpow_le_rpow hlogx.le (Real.log_le_log hx0 h.le) hA.le
    have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    calc ‖BHB.SW.psi χ x‖ ≤ (Real.log 4 + 4) * x := h1
      _ = (Real.log 4 + 4) * x * Real.log x ^ A / Real.log x ^ A := by
        field_simp
      _ ≤ (Real.log 4 + 4) * x * Real.log x₀ ^ A / Real.log x ^ A := by
        gcongr
      _ = (Real.log 4 + 4) * Real.log x₀ ^ A * x / Real.log x ^ A := by ring
      _ ≤ max C₁ ((Real.log 4 + 4) * Real.log x₀ ^ A) * x / Real.log x ^ A := by
        gcongr
        exact le_max_right _ _
end
end Src_BHB_SW_Main

section Src_BHB_Arith_Basic

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real

noncomputable section

namespace BHB.Arith

def eps (θ : ℝ) : ℝ := (1 - 2 * θ) / 40

def A0 (θ T : ℝ) : ℝ := T ^ (1 - 3 * eps θ)

def zcut (θ T : ℝ) : ℝ := T ^ (1 - θ - 8 * eps θ)

def c0 (θ T : ℝ) : ℝ := T ^ (θ + 5 * eps θ)

def X0 (θ T : ℝ) : ℝ := T ^ (1 + θ + 2 * eps θ)

def Wsc (θ T : ℝ) : ℝ := T ^ ((1 - θ) / 2 - eps θ)

def X1 (θ T : ℝ) : ℝ := T ^ (1 - 2 * eps θ)

def delta (n : ℕ) : ℝ := if n = 1 then 1 else 0

def lg (i n : ℕ) : ℝ := if n = 0 then 0 else Real.log n ^ i

def vm (i n : ℕ) : ℝ := Λ n * Real.log n ^ i

def cut (X : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ := if (n : ℝ) ≤ X then a n else 0

def cutgt (X : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ := if X < (n : ℝ) then a n else 0

def dconv (a b : ℕ → ℝ) (n : ℕ) : ℝ := ∑ d ∈ n.divisorsAntidiagonal, a d.1 * b d.2

def convL : List (ℕ → ℝ) → ℕ → ℝ
  | [] => delta
  | f :: l => dconv f (convL l)

def rd (a : ℕ → ℝ) (g r : ℕ) (m : ℕ) : ℝ := if Nat.Coprime m r then a (g * m) else 0

def sml (i g D : ℕ) (x : ℕ) : ℝ :=
  if x ≠ 0 ∧ Nat.Coprime x D then Real.log ((g : ℝ) * x) ^ i else 0

def smoothConv (is : List ℕ) : ℕ → ℝ := convL (is.map lg)

def seqA (F : ℕ → ℝ) (is : List ℕ) (i : ℕ) : ℕ → ℝ := dconv (dconv F (smoothConv is)) (vm i)

def bT (θ T : ℝ) (k : ℕ) : ℝ := if k ∈ Krange θ T then bcoef θ T k else 0

def bTlog (θ T : ℝ) (k : ℕ) : ℝ := bT θ T k * Real.log k

def dtau : ℕ → ℕ → ℝ
  | 0, n => if n = 1 then 1 else 0
  | s + 1, n => ∑ d ∈ n.divisors, dtau s d

def DB (s : ℕ) (B : ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, |a n| ≤ B * (1 + Real.log n) ^ s * dtau s n

def SuppLe (X : ℝ) (a : ℕ → ℝ) : Prop := ∀ n : ℕ, X < (n : ℝ) → a n = 0

def SuppGt (X : ℝ) (a : ℕ → ℝ) : Prop := ∀ n : ℕ, (n : ℝ) ≤ X → a n = 0

def IsRough (θ T B : ℝ) (f : ℕ → ℝ) : Prop := DB 2 B f ∧ SuppLe (zcut θ T) f

def IsSmooth (B : ℝ) (f : ℕ → ℝ) : Prop :=
  ∃ i g D : ℕ, i ≤ 2 ∧ 1 ≤ g ∧ 1 ≤ D ∧ f = sml i g D ∧ (1 + Real.log g) ^ 2 * dtau 2 D ≤ B

def wt (g r : ℕ) : ℝ := dtau 2 g ^ 16 * dtau 2 r ^ 8

structure Adm (H : ℝ → ℝ) : Prop where
  zero : H 0 = 0
  decay : ∀ K : ℕ, ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → |H x| ≤ C / (1 + x) ^ K
  deriv : ∃ H' : ℝ → ℝ, (∀ x, HasDerivAt H (H' x) x) ∧ Continuous H' ∧
    ∀ K : ℕ, ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → |H' x| ≤ C / (1 + x) ^ K
  mellin0 : ∃ G : ℝ → ℂ, Integrable G ∧ ∀ x : ℝ, 0 < x →
    (H x : ℂ) = ∫ t : ℝ, G t * Complex.exp (I * t * Real.log x)
  mellin2 : ∃ G : ℝ → ℂ, Integrable G ∧ ∀ x : ℝ, 0 < x →
    ((x ^ 2 * H x : ℝ) : ℂ) = ∫ t : ℝ, G t * Complex.exp (I * t * Real.log x)

def hside (h : ℝ → ℝ) (s : ℤ) (x : ℝ) : ℝ := h ((s : ℝ) * x)

def TW0 (H : ℝ → ℝ) (b : ℕ → ℝ) (c : ℝ) {q : ℕ} (ψ : DirichletCharacter ℂ q) : ℂ :=
  ∑' m : ℕ, (b m : ℂ) * ψ (m : ZMod q) * (H (c * m) : ℂ)

open scoped Classical in

def P0 (H : ℝ → ℝ) (b : ℕ → ℝ) (r : ℕ) (T : ℝ) (Q : ℕ) : ℝ :=
  ∑ q ∈ Finset.Ioc Q (2 * Q), ((q : ℝ) / (Nat.totient q : ℝ)) *
    ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.IsPrimitive),
      ‖TW0 H b (2 * π / (q * r * T)) ψ‖

def LCB (θ : ℝ) (H : ℝ → ℝ) (T : ℝ) (g₀ : ℕ) (b : ℕ → ℝ) (K : ℝ) : Prop :=
  ∀ r Q : ℕ, 1 ≤ r → 1 ≤ Q → ((g₀ * r * Q : ℕ) : ℝ) ≤ T ^ θ →
    P0 H b r T Q ≤ K * (r * T * (Q + (Q : ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ)))

def SCB (θ : ℝ) (H : ℝ → ℝ) (T A : ℝ) (g₀ : ℕ) (b : ℕ → ℝ) (K : ℝ) : Prop :=
  ∀ (r q : ℕ) (ψ : DirichletCharacter ℂ q), 1 ≤ r → 2 ≤ q → (q : ℝ) ≤ Real.log T ^ A →
    ((g₀ * r * q : ℕ) : ℝ) ≤ T ^ θ → ψ.IsPrimitive →
    ‖TW0 H b (2 * π / (q * r * T)) ψ‖ ≤ K * (q * r * T)

def LCU (θ : ℝ) (H : ℝ → ℝ) (T : ℝ) (a : ℕ → ℝ) (K : ℝ) : Prop :=
  ∀ g r Q : ℕ, 1 ≤ g → 1 ≤ r → 1 ≤ Q → ((g * r * Q : ℕ) : ℝ) ≤ T ^ θ →
    P0 H (rd a g r) r T Q
      ≤ K * wt g r * (r * T * (Q + (Q : ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ)))

def SCU (θ : ℝ) (H : ℝ → ℝ) (T A : ℝ) (a : ℕ → ℝ) (K : ℝ) : Prop :=
  ∀ (g r q : ℕ) (ψ : DirichletCharacter ℂ q), 1 ≤ g → 1 ≤ r → 2 ≤ q →
    (q : ℝ) ≤ Real.log T ^ A → ((g * r * q : ℕ) : ℝ) ≤ T ^ θ → ψ.IsPrimitive →
    ‖TW0 H (rd a g r) (2 * π / (q * r * T)) ψ‖ ≤ K * wt g r * (q * r * T)

def cdev (k : ℕ) (s : ℤ) (u : ℕ) : ℂ := e ((s : ℝ) * u / k) - ((rmean k u : ℝ) : ℂ)

def Dev (h : ℝ → ℝ) (T : ℝ) (a : ℕ → ℝ) (k : ℕ) (s : ℤ) : ℂ :=
  ∑' u : ℕ, (a u : ℂ) * (cdev k s u * (h ((s : ℝ) * (2 * π * ((u : ℝ) / k) / T)) : ℂ))

def DevSum (h : ℝ → ℝ) (θ T : ℝ) (a : ℕ → ℝ) (s : ℤ) : ℝ :=
  ∑ k ∈ Krange θ T, (1 / (k : ℝ)) * ‖Dev h T a k s‖

end BHB.Arith
end
end Src_BHB_Arith_Basic

section Src_BHB_Arith_Divisor

open scoped BigOperators ArithmeticFunction Real

noncomputable section

namespace BHB.Arith

theorem dtau_zero_right (s : ℕ) : dtau s 0 = 0 := by
  cases s with
  | zero => simp [dtau]
  | succ s => simp [dtau]

theorem dtau_nonneg (s n : ℕ) : 0 ≤ dtau s n := by
  induction s generalizing n with
  | zero => unfold dtau; split_ifs <;> norm_num
  | succ s ih => unfold dtau; exact Finset.sum_nonneg fun d _ => ih d

theorem dtau_one_right (s : ℕ) : dtau s 1 = 1 := by
  induction s with
  | zero => simp [dtau]
  | succ s ih => simp [dtau, ih]

theorem dtau_succ (s n : ℕ) : dtau (s + 1) n = ∑ d ∈ n.divisors, dtau s d := by
  rw [dtau]

theorem dtau_zero_left (n : ℕ) : dtau 0 n = if n = 1 then 1 else 0 := by
  rw [dtau]

theorem dtau_eq_zeta_pow (s n : ℕ) :
    dtau s n
      = (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) ^ s) n := by
  induction s generalizing n with
  | zero => rw [dtau_zero_left, pow_zero, ArithmeticFunction.one_apply]
  | succ s ih =>
    rw [dtau_succ, pow_succ, ArithmeticFunction.coe_mul_zeta_apply]
    exact Finset.sum_congr rfl fun d _ => ih d

theorem dtau_one {n : ℕ} (hn : n ≠ 0) : dtau 1 n = 1 := by
  rw [dtau_succ]
  simp only [dtau_zero_left]
  rw [Finset.sum_ite_eq' n.divisors 1 (fun _ => (1 : ℝ))]
  simp [hn]

theorem dtau_two (n : ℕ) : dtau 2 n = n.divisors.card := by
  rw [dtau_succ,
    Finset.sum_congr rfl fun d hd => dtau_one (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))]
  simp

theorem dtau_le_succ (s n : ℕ) : dtau s n ≤ dtau (s + 1) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [dtau_zero_right, dtau_zero_right]
  · rw [dtau_succ]
    exact Finset.single_le_sum (f := fun d => dtau s d) (fun d _ => dtau_nonneg s d)
      (Nat.mem_divisors_self n hn.ne')

theorem dtau_mono {s t : ℕ} (h : s ≤ t) (n : ℕ) : dtau s n ≤ dtau t n := by
  induction t, h using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih => exact ih.trans (dtau_le_succ t n)

theorem one_le_dtau {s : ℕ} (hs : 1 ≤ s) {n : ℕ} (hn : n ≠ 0) : 1 ≤ dtau s n := by
  rw [← dtau_one hn]
  exact dtau_mono hs n

theorem dtau_add (s t n : ℕ) :
    dtau (s + t) n = ∑ d ∈ n.divisorsAntidiagonal, dtau s d.1 * dtau t d.2 := by
  rw [dtau_eq_zeta_pow, pow_add, ArithmeticFunction.mul_apply]
  exact Finset.sum_congr rfl fun d _ => by rw [dtau_eq_zeta_pow, dtau_eq_zeta_pow]

theorem dtau_mul_le (s a b : ℕ) : dtau s (a * b) ≤ dtau s a * dtau s b := by
  induction s generalizing a b with
  | zero =>
    simp only [dtau_zero_left]
    by_cases ha : a = 1
    · subst ha; simp
    · have : a * b ≠ 1 := fun h => ha (Nat.eq_one_of_mul_eq_one_right h)
      simp [ha, this]
  | succ s ih =>
    rw [dtau_succ, dtau_succ, dtau_succ, Nat.divisors_mul, Finset.mul_def, Finset.sum_mul_sum,
      ← Finset.sum_product']
    refine (Finset.sum_image_le_of_nonneg fun u _ => dtau_nonneg s u).trans ?_
    exact Finset.sum_le_sum fun p _ => ih p.1 p.2

theorem dtau_dvd_le {s : ℕ} (hs : 1 ≤ s) {d n : ℕ} (h : d ∣ n) (hn : n ≠ 0) :
    dtau s d ≤ dtau s n := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [dtau_succ, dtau_succ]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Nat.divisors_subset_of_dvd hn h)
    fun i _ _ => dtau_nonneg s i

theorem dtau_mul_dtau_le (s t n : ℕ) : dtau s n * dtau t n ≤ dtau (s * t) n := by
  induction t generalizing n with
  | zero =>
    rw [Nat.mul_zero, dtau_zero_left]
    split_ifs with h
    · subst h; rw [dtau_one_right, mul_one]
    · rw [mul_zero]
  | succ t ih =>
    rw [Nat.mul_succ, dtau_add (s * t) s, dtau_succ t n,
      ← Nat.sum_divisorsAntidiagonal (fun i _ => dtau t i),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hpn, -⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    calc dtau s n * dtau t p.1 ≤ (dtau s p.1 * dtau s p.2) * dtau t p.1 := by
          rw [← hpn]
          exact mul_le_mul_of_nonneg_right (dtau_mul_le s p.1 p.2) (dtau_nonneg t p.1)
      _ = (dtau s p.1 * dtau t p.1) * dtau s p.2 := by ring
      _ ≤ dtau (s * t) p.1 * dtau s p.2 :=
          mul_le_mul_of_nonneg_right (ih p.1) (dtau_nonneg s p.2)

theorem dtau_succ_le_pow (s n : ℕ) : dtau (s + 1) n ≤ dtau 2 n ^ s := by
  induction s generalizing n with
  | zero =>
    rw [pow_zero]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [dtau_zero_right]; exact zero_le_one
    · rw [dtau_one hn.ne']
  | succ s ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [dtau_zero_right]; exact pow_nonneg (dtau_nonneg 2 0) _
    · rw [dtau_succ]
      calc ∑ d ∈ n.divisors, dtau (s + 1) d ≤ ∑ _d ∈ n.divisors, dtau 2 n ^ s := by
            refine Finset.sum_le_sum fun d hd => (ih d).trans ?_
            exact pow_le_pow_left₀ (dtau_nonneg 2 d)
              (dtau_dvd_le (by norm_num) (Nat.dvd_of_mem_divisors hd) hn.ne') s
        _ = dtau 2 n ^ (s + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← dtau_two, pow_succ, mul_comm]

theorem dtau_pow_le (s e : ℕ) {n : ℕ} (hn : n ≠ 0) : dtau s n ^ e ≤ dtau (s ^ e) n := by
  induction e with
  | zero => rw [pow_zero, pow_zero, dtau_one hn]
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (mul_le_mul_of_nonneg_right ih (dtau_nonneg s n)).trans (dtau_mul_dtau_le (s ^ e) s n)

theorem sum_Icc_sum_antidiag_le (N : ℕ) (F : ℕ → ℕ → ℝ) (hF : ∀ d e, 0 ≤ F d e) :
    ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal, F p.1 p.2
      ≤ ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N, F d e := by
  have h : ∀ (n : ℕ) (p : ℕ × ℕ), n ∈ Finset.Icc 1 N ∧ p ∈ n.divisorsAntidiagonal ↔
      n ∈ ({p.1 * p.2} : Finset ℕ) ∧
        p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p => p.1 * p.2 ≤ N := by
    intro n p
    simp only [Finset.mem_Icc, Nat.mem_divisorsAntidiagonal, Finset.mem_singleton,
      Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨-, h2⟩, h3, h4⟩
      subst h3
      have hp1 : 0 < p.1 := Nat.pos_of_ne_zero (left_ne_zero_of_mul h4)
      have hp2 : 0 < p.2 := Nat.pos_of_ne_zero (right_ne_zero_of_mul h4)
      exact ⟨rfl, ⟨⟨hp1, (Nat.le_mul_of_pos_right _ hp2).trans h2⟩,
        ⟨hp2, (Nat.le_mul_of_pos_left _ hp1).trans h2⟩⟩, h2⟩
    · rintro ⟨rfl, ⟨⟨h1, -⟩, ⟨h2, -⟩⟩, h3⟩
      exact ⟨⟨Nat.mul_pos h1 h2, h3⟩, rfl, (Nat.mul_pos h1 h2).ne'⟩
  rw [Finset.sum_comm' h]
  simp only [Finset.sum_singleton]
  rw [← Finset.sum_product']
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ => hF p.1 p.2

theorem sum_Icc_one_div_le_one_add_log (N : ℕ) :
    ∑ e ∈ Finset.Icc 1 N, (1 : ℝ) / e ≤ 1 + Real.log N := by
  have h := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa only [one_div] using h

theorem one_add_log_natCast_nonneg (n : ℕ) : 0 ≤ 1 + Real.log n := by
  have := Real.log_natCast_nonneg n
  linarith

theorem one_le_one_add_log_natCast (n : ℕ) : 1 ≤ 1 + Real.log n := by
  have := Real.log_natCast_nonneg n
  linarith

theorem sum_dtau_div_le (s N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, dtau s n / n ≤ (1 + Real.log N) ^ s := by
  induction s with
  | zero =>
    rw [pow_zero]
    calc ∑ n ∈ Finset.Icc 1 N, dtau 0 n / n
        ≤ ∑ n ∈ Finset.Icc 1 N, if n = 1 then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [dtau_zero_left]
          split_ifs with h
          · subst h; simp
          · simp
      _ ≤ 1 := by
          rw [Finset.sum_ite_eq' (Finset.Icc 1 N) 1 (fun _ => (1 : ℝ))]
          split_ifs <;> norm_num
  | succ s ih =>
    calc ∑ n ∈ Finset.Icc 1 N, dtau (s + 1) n / n
        = ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal,
            (dtau s p.1 / p.1) * (1 / p.2) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [dtau_succ, ← Nat.sum_divisorsAntidiagonal (fun i _ => dtau s i), Finset.sum_div]
          refine Finset.sum_congr rfl fun p hp => ?_
          obtain ⟨hpn, -⟩ := Nat.mem_divisorsAntidiagonal.mp hp
          rw [← hpn, Nat.cast_mul, div_mul_div_comm, mul_one]
      _ ≤ ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N, (dtau s d / d) * (1 / e) :=
          sum_Icc_sum_antidiag_le N (fun d e => (dtau s d / d) * (1 / e)) fun d e =>
            mul_nonneg (div_nonneg (dtau_nonneg s d) (Nat.cast_nonneg d))
              (div_nonneg zero_le_one (Nat.cast_nonneg e))
      _ = (∑ d ∈ Finset.Icc 1 N, dtau s d / d) * ∑ e ∈ Finset.Icc 1 N, (1 : ℝ) / e := by
          rw [Finset.sum_mul_sum]
      _ ≤ (1 + Real.log N) ^ s * (1 + Real.log N) :=
          mul_le_mul ih (sum_Icc_one_div_le_one_add_log N)
            (Finset.sum_nonneg fun e _ => div_nonneg zero_le_one (Nat.cast_nonneg e))
            (pow_nonneg (one_add_log_natCast_nonneg N) s)
      _ = (1 + Real.log N) ^ (s + 1) := (pow_succ _ _).symm

theorem sum_dtau_le (s N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, dtau s n ≤ N * (1 + Real.log N) ^ s := by
  calc ∑ n ∈ Finset.Icc 1 N, dtau s n ≤ ∑ n ∈ Finset.Icc 1 N, N * (dtau s n / n) := by
        refine Finset.sum_le_sum fun n hn => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast h1
        have hnN : (n : ℝ) ≤ N := by exact_mod_cast h2
        rw [← mul_div_assoc, le_div_iff₀ hn0, mul_comm]
        exact mul_le_mul_of_nonneg_right hnN (dtau_nonneg s n)
    _ = N * ∑ n ∈ Finset.Icc 1 N, dtau s n / n := by rw [Finset.mul_sum]
    _ ≤ N * (1 + Real.log N) ^ s :=
        mul_le_mul_of_nonneg_left (sum_dtau_div_le s N) (Nat.cast_nonneg N)

theorem sum_dtau_pow_div_le (s e N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, dtau s n ^ e / n ≤ (1 + Real.log N) ^ (s ^ e) := by
  refine le_trans (Finset.sum_le_sum fun n hn => ?_) (sum_dtau_div_le (s ^ e) N)
  have h1 := (Finset.mem_Icc.mp hn).1
  exact div_le_div_of_nonneg_right (dtau_pow_le s e (by omega)) (Nat.cast_nonneg n)

theorem div_totient_le {r : ℕ} (hr : 1 ≤ r) : (r : ℝ) / (Nat.totient r : ℝ) ≤ dtau 2 r := by
  have hφ : 0 < Nat.totient r := Nat.totient_pos.mpr hr
  have h : r ≤ r.divisors.card * Nat.totient r := by
    calc r = ∑ d ∈ r.divisors, Nat.totient d := (Nat.sum_totient r).symm
      _ ≤ ∑ _d ∈ r.divisors, Nat.totient r :=
          Finset.sum_le_sum fun d hd =>
            Nat.le_of_dvd hφ (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
      _ = r.divisors.card * Nat.totient r := by rw [Finset.sum_const, smul_eq_mul]
  rw [dtau_two, div_le_iff₀ (by exact_mod_cast hφ)]
  exact_mod_cast h

theorem DB.zero {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (h : DB s B a) : a 0 = 0 := by
  have h0 := h 0
  rw [dtau_zero_right, mul_zero] at h0
  exact abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))

theorem DB.nonneg {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (h : DB s B a) : 0 ≤ B := by
  have h1 := h 1
  rw [dtau_one_right, Nat.cast_one, Real.log_one, add_zero, one_pow, mul_one, mul_one] at h1
  exact (abs_nonneg _).trans h1

theorem DB.abs_le_of_le {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (h : DB s B a) (hB : 0 ≤ B) {n N : ℕ}
    (hnN : n ≤ N) : |a n| ≤ B * (1 + Real.log N) ^ s * dtau s n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [h.zero, abs_zero, dtau_zero_right, mul_zero]
  · refine (h n).trans ?_
    have hl : 1 + Real.log n ≤ 1 + Real.log N := by
      have := Real.log_le_log (by exact_mod_cast hn : (0 : ℝ) < n)
        (by exact_mod_cast hnN : (n : ℝ) ≤ N)
      linarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (one_add_log_natCast_nonneg n) hl s) hB)
      (dtau_nonneg s n)

theorem DB.mono {s t : ℕ} {B B' : ℝ} {a : ℕ → ℝ} (h : DB s B a) (hst : s ≤ t) (hB : B ≤ B')
    (hB0 : 0 ≤ B) : DB t B' a := by
  intro n
  have h0 := one_add_log_natCast_nonneg n
  have h1 := one_le_one_add_log_natCast n
  calc |a n| ≤ B * (1 + Real.log n) ^ s * dtau s n := h n
    _ ≤ B' * (1 + Real.log n) ^ t * dtau t n :=
        mul_le_mul (mul_le_mul hB (pow_le_pow_right₀ h1 hst) (pow_nonneg h0 s) (hB0.trans hB))
          (dtau_mono hst n) (dtau_nonneg s n) (mul_nonneg (hB0.trans hB) (pow_nonneg h0 t))

theorem DB.add {s : ℕ} {B B' : ℝ} {a b : ℕ → ℝ} (ha : DB s B a) (hb : DB s B' b) :
    DB s (B + B') (fun n => a n + b n) := by
  intro n
  have := abs_add_le (a n) (b n)
  have h1 := ha n
  have h2 := hb n
  have e : (B + B') * (1 + Real.log n) ^ s * dtau s n
      = B * (1 + Real.log n) ^ s * dtau s n + B' * (1 + Real.log n) ^ s * dtau s n := by ring
  rw [e]
  linarith

theorem DB.smul {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (ha : DB s B a) (c : ℝ) :
    DB s (|c| * B) (fun n => c * a n) := by
  intro n
  rw [abs_mul, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using ha n) (abs_nonneg c)

theorem DB.cut {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (h : DB s B a) (hB : 0 ≤ B) (X : ℝ) :
    DB s B (cut X a) := by
  intro n
  unfold BHB.Arith.cut
  split_ifs
  · exact h n
  · rw [abs_zero]
    have h1 := dtau_nonneg s n
    have h2 : 0 ≤ 1 + Real.log n := by
      have := Real.log_natCast_nonneg n
      linarith
    exact mul_nonneg (mul_nonneg hB (pow_nonneg h2 s)) h1

theorem DB.cutgt {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (h : DB s B a) (hB : 0 ≤ B) (X : ℝ) :
    DB s B (cutgt X a) := by
  intro n
  unfold BHB.Arith.cutgt
  split_ifs
  · exact h n
  · rw [abs_zero]
    have h1 := dtau_nonneg s n
    have h2 : 0 ≤ 1 + Real.log n := by
      have := Real.log_natCast_nonneg n
      linarith
    exact mul_nonneg (mul_nonneg hB (pow_nonneg h2 s)) h1

theorem DB.dconv {s t : ℕ} {B B' : ℝ} {a b : ℕ → ℝ} (ha : DB s B a) (hb : DB t B' b)
    (hB : 0 ≤ B) (hB' : 0 ≤ B') : DB (s + t) (B * B') (dconv a b) := by
  intro n
  unfold BHB.Arith.dconv
  have hL := one_add_log_natCast_nonneg n
  calc |∑ p ∈ n.divisorsAntidiagonal, a p.1 * b p.2|
      ≤ ∑ p ∈ n.divisorsAntidiagonal, |a p.1 * b p.2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ n.divisorsAntidiagonal,
          (B * B' * (1 + Real.log n) ^ (s + t)) * (dtau s p.1 * dtau t p.2) := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨hpn, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hp
        have hp1 : 0 < p.1 := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hpn ▸ hn0))
        have hp2 : 0 < p.2 := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hpn ▸ hn0))
        have h1 : p.1 ≤ n := hpn ▸ Nat.le_mul_of_pos_right _ hp2
        have h2 : p.2 ≤ n := hpn ▸ Nat.le_mul_of_pos_left _ hp1
        rw [abs_mul]
        calc |a p.1| * |b p.2|
            ≤ (B * (1 + Real.log n) ^ s * dtau s p.1)
                * (B' * (1 + Real.log n) ^ t * dtau t p.2) :=
              mul_le_mul (ha.abs_le_of_le hB h1) (hb.abs_le_of_le hB' h2) (abs_nonneg _)
                (mul_nonneg (mul_nonneg hB (pow_nonneg hL s)) (dtau_nonneg s p.1))
          _ = (B * B' * (1 + Real.log n) ^ (s + t)) * (dtau s p.1 * dtau t p.2) := by
              rw [pow_add]; ring
    _ = B * B' * (1 + Real.log n) ^ (s + t) * dtau (s + t) n := by
        rw [← Finset.mul_sum, dtau_add]

theorem DB.rd {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (h : DB s B a) (hB : 0 ≤ B) {g : ℕ} (hg : 1 ≤ g)
    (r : ℕ) : DB s (B * ((1 + Real.log g) ^ s * dtau s g)) (rd a g r) := by
  intro m
  unfold BHB.Arith.rd
  have hg0 := Real.log_natCast_nonneg g
  have hm0 := Real.log_natCast_nonneg m
  have hRHS : 0 ≤ B * ((1 + Real.log g) ^ s * dtau s g) * (1 + Real.log m) ^ s * dtau s m :=
    mul_nonneg (mul_nonneg (mul_nonneg hB (mul_nonneg (pow_nonneg (one_add_log_natCast_nonneg g) s)
      (dtau_nonneg s g))) (pow_nonneg (one_add_log_natCast_nonneg m) s)) (dtau_nonneg s m)
  split_ifs with hc
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Nat.mul_zero, h.zero, abs_zero]; exact hRHS
    · have hlog : Real.log ((g * m : ℕ) : ℝ) = Real.log g + Real.log m := by
        rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (by omega : g ≠ 0))
          (by exact_mod_cast hm.ne')]
      have h1 : 1 + Real.log ((g * m : ℕ) : ℝ) ≤ (1 + Real.log g) * (1 + Real.log m) := by
        rw [hlog]; nlinarith [mul_nonneg hg0 hm0]
      calc |a (g * m)| ≤ B * (1 + Real.log ((g * m : ℕ) : ℝ)) ^ s * dtau s (g * m) := h _
        _ ≤ B * ((1 + Real.log g) * (1 + Real.log m)) ^ s * (dtau s g * dtau s m) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (one_add_log_natCast_nonneg _) h1 s) hB)
              (dtau_mul_le s g m) (dtau_nonneg _ _)
              (mul_nonneg hB (pow_nonneg (mul_nonneg (one_add_log_natCast_nonneg g)
                (one_add_log_natCast_nonneg m)) s))
        _ = B * ((1 + Real.log g) ^ s * dtau s g) * (1 + Real.log m) ^ s * dtau s m := by
            rw [mul_pow]; ring
  · rw [abs_zero]; exact hRHS

theorem DB_lg {i : ℕ} (hi : i ≤ 2) : DB 2 1 (lg i) := by
  intro n
  unfold lg
  split_ifs with h
  · subst h; simp [dtau_zero_right]
  · have h0 := Real.log_natCast_nonneg n
    have h1 : 1 ≤ dtau 2 n := one_le_dtau (by norm_num) h
    rw [abs_of_nonneg (pow_nonneg h0 i), one_mul]
    calc Real.log n ^ i ≤ (1 + Real.log n) ^ i := pow_le_pow_left₀ h0 (by linarith) i
      _ ≤ (1 + Real.log n) ^ 2 := pow_le_pow_right₀ (by linarith) hi
      _ ≤ (1 + Real.log n) ^ 2 * dtau 2 n :=
          le_mul_of_one_le_right (pow_nonneg (by linarith) 2) h1

theorem DB_vm {i : ℕ} (hi : i ≤ 1) : DB 2 1 (vm i) := by
  intro n
  unfold vm
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [dtau_zero_right]
  · have h0 := Real.log_natCast_nonneg n
    have hΛ0 : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
    have hΛ : Λ n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
    have h1 : 1 ≤ dtau 2 n := one_le_dtau (by norm_num) hn.ne'
    rw [abs_of_nonneg (mul_nonneg hΛ0 (pow_nonneg h0 i)), one_mul]
    calc Λ n * Real.log n ^ i ≤ (1 + Real.log n) * (1 + Real.log n) ^ i :=
          mul_le_mul (by linarith) (pow_le_pow_left₀ h0 (by linarith) i) (pow_nonneg h0 i)
            (by linarith)
      _ = (1 + Real.log n) ^ (i + 1) := (pow_succ' _ _).symm
      _ ≤ (1 + Real.log n) ^ 2 := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ (1 + Real.log n) ^ 2 * dtau 2 n :=
          le_mul_of_one_le_right (pow_nonneg (by linarith) 2) h1

theorem DB_sml {i g : ℕ} (hi : i ≤ 2) (hg : 1 ≤ g) (D : ℕ) :
    DB 2 ((1 + Real.log g) ^ 2) (sml i g D) := by
  intro x
  unfold sml
  have hg0 := Real.log_natCast_nonneg g
  have hx0 := Real.log_natCast_nonneg x
  split_ifs with h
  · obtain ⟨hx, -⟩ := h
    have hlog : Real.log ((g : ℝ) * x) = Real.log g + Real.log x :=
      Real.log_mul (by exact_mod_cast (by omega : g ≠ 0)) (by exact_mod_cast hx)
    have hb0 : 0 ≤ Real.log ((g : ℝ) * x) := by rw [hlog]; linarith
    have hb1 : Real.log ((g : ℝ) * x) ≤ (1 + Real.log g) * (1 + Real.log x) := by
      rw [hlog]; nlinarith [mul_nonneg hg0 hx0]
    have hone : 1 ≤ (1 + Real.log g) * (1 + Real.log x) := by nlinarith [mul_nonneg hg0 hx0]
    have h1 : 1 ≤ dtau 2 x := one_le_dtau (by norm_num) hx
    rw [abs_of_nonneg (pow_nonneg hb0 i)]
    calc Real.log ((g : ℝ) * x) ^ i ≤ ((1 + Real.log g) * (1 + Real.log x)) ^ i :=
          pow_le_pow_left₀ hb0 hb1 i
      _ ≤ ((1 + Real.log g) * (1 + Real.log x)) ^ 2 := pow_le_pow_right₀ hone hi
      _ = (1 + Real.log g) ^ 2 * (1 + Real.log x) ^ 2 := mul_pow _ _ _
      _ ≤ (1 + Real.log g) ^ 2 * (1 + Real.log x) ^ 2 * dtau 2 x :=
          le_mul_of_one_le_right (by positivity) h1
  · rw [abs_zero]
    exact mul_nonneg (by positivity) (dtau_nonneg 2 x)

theorem DB_zero_delta : DB 0 1 delta := by
  intro n
  unfold delta
  rw [dtau_zero_left]
  split_ifs <;> simp

theorem DB_convL {B : ℝ} (hB : 1 ≤ B) (l : List (ℕ → ℝ)) (h : ∀ f ∈ l, DB 2 B f) :
    DB (2 * l.length) (B ^ l.length) (convL l) := by
  induction l with
  | nil => simpa [convL] using DB_zero_delta
  | cons f l ih =>
    have h1 := DB.dconv (h f List.mem_cons_self)
      (ih fun f' hf' => h f' (List.mem_cons_of_mem _ hf')) (by linarith)
      (pow_nonneg (by linarith) _)
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm, pow_succ']
    exact h1

theorem DB.sum_abs_le {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (h : DB s B a) (hB : 0 ≤ B) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, |a n| ≤ B * N * (1 + Real.log N) ^ (2 * s) := by
  have hL := one_add_log_natCast_nonneg N
  calc ∑ n ∈ Finset.Icc 1 N, |a n|
      ≤ ∑ n ∈ Finset.Icc 1 N, B * (1 + Real.log N) ^ s * dtau s n :=
        Finset.sum_le_sum fun n hn => h.abs_le_of_le hB (Finset.mem_Icc.mp hn).2
    _ = B * (1 + Real.log N) ^ s * ∑ n ∈ Finset.Icc 1 N, dtau s n := by rw [Finset.mul_sum]
    _ ≤ B * (1 + Real.log N) ^ s * (N * (1 + Real.log N) ^ s) :=
        mul_le_mul_of_nonneg_left (sum_dtau_le s N) (mul_nonneg hB (pow_nonneg hL s))
    _ = B * N * (1 + Real.log N) ^ (2 * s) := by rw [two_mul, pow_add]; ring

theorem DB.sum_abs_div_le {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (h : DB s B a) (hB : 0 ≤ B) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, |a n| / n ≤ B * (1 + Real.log N) ^ (2 * s) := by
  have hL := one_add_log_natCast_nonneg N
  calc ∑ n ∈ Finset.Icc 1 N, |a n| / n
      ≤ ∑ n ∈ Finset.Icc 1 N, B * (1 + Real.log N) ^ s * (dtau s n / n) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (h.abs_le_of_le hB (Finset.mem_Icc.mp hn).2)
          (Nat.cast_nonneg n)
    _ = B * (1 + Real.log N) ^ s * ∑ n ∈ Finset.Icc 1 N, dtau s n / n := by rw [Finset.mul_sum]
    _ ≤ B * (1 + Real.log N) ^ s * (1 + Real.log N) ^ s :=
        mul_le_mul_of_nonneg_left (sum_dtau_div_le s N) (mul_nonneg hB (pow_nonneg hL s))
    _ = B * (1 + Real.log N) ^ (2 * s) := by rw [two_mul, pow_add]; ring

theorem DB.sum_sq_le {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (h : DB s B a) (hB : 0 ≤ B) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, a n ^ 2 ≤ B ^ 2 * N * (1 + Real.log N) ^ (2 * s + s * s) := by
  have hL := one_add_log_natCast_nonneg N
  calc ∑ n ∈ Finset.Icc 1 N, a n ^ 2
      ≤ ∑ n ∈ Finset.Icc 1 N, B ^ 2 * (1 + Real.log N) ^ (2 * s) * dtau (s * s) n := by
        refine Finset.sum_le_sum fun n hn => ?_
        have h1 := h.abs_le_of_le hB (Finset.mem_Icc.mp hn).2
        calc a n ^ 2 = |a n| ^ 2 := (sq_abs _).symm
          _ ≤ (B * (1 + Real.log N) ^ s * dtau s n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = B ^ 2 * (1 + Real.log N) ^ (2 * s) * (dtau s n * dtau s n) := by
              rw [two_mul, pow_add]; ring
          _ ≤ B ^ 2 * (1 + Real.log N) ^ (2 * s) * dtau (s * s) n :=
              mul_le_mul_of_nonneg_left (dtau_mul_dtau_le s s n)
                (mul_nonneg (sq_nonneg B) (pow_nonneg hL _))
    _ = B ^ 2 * (1 + Real.log N) ^ (2 * s) * ∑ n ∈ Finset.Icc 1 N, dtau (s * s) n := by
        rw [Finset.mul_sum]
    _ ≤ B ^ 2 * (1 + Real.log N) ^ (2 * s) * (N * (1 + Real.log N) ^ (s * s)) :=
        mul_le_mul_of_nonneg_left (sum_dtau_le (s * s) N)
          (mul_nonneg (sq_nonneg B) (pow_nonneg hL _))
    _ = B ^ 2 * N * (1 + Real.log N) ^ (2 * s + s * s) := by
        rw [pow_add (1 + Real.log N) (2 * s) (s * s)]; ring

theorem decay_le_dyadic (K : ℕ) {X : ℝ} (hX : 0 < X) (n J : ℕ) (hn : (n : ℝ) ≤ 2 ^ J * X) :
    1 / (1 + (n : ℝ) / X) ^ K
      ≤ ∑ j ∈ Finset.range (J + 1),
          if (n : ℝ) ≤ 2 ^ j * X then (2 : ℝ) ^ K / 2 ^ (j * K) else 0 := by
  have hnX : 0 ≤ (n : ℝ) / X := div_nonneg (Nat.cast_nonneg n) hX.le
  induction J with
  | zero =>
    rw [Finset.sum_range_one, if_pos hn, Nat.zero_mul, pow_zero, div_one]
    have h1 : 1 ≤ (1 + (n : ℝ) / X) ^ K := one_le_pow₀ (by linarith)
    calc 1 / (1 + (n : ℝ) / X) ^ K ≤ 1 := by
          rw [div_le_one (by positivity)]; exact h1
      _ ≤ 2 ^ K := one_le_pow₀ (by norm_num)
  | succ J ih =>
    rw [Finset.sum_range_succ]
    by_cases h : (n : ℝ) ≤ 2 ^ J * X
    · refine (ih h).trans (le_add_of_nonneg_right ?_)
      rw [if_pos hn]
      positivity
    · rw [not_le] at h
      rw [if_pos hn]
      refine le_trans ?_ (le_add_of_nonneg_left
        (Finset.sum_nonneg fun j _ => by split_ifs <;> positivity))
      have h2 : (2 : ℝ) ^ J ≤ 1 + n / X := by
        have : (2 : ℝ) ^ J < n / X := by rw [lt_div_iff₀ hX]; exact h
        linarith
      have e : (2 : ℝ) ^ K / 2 ^ ((J + 1) * K) = 1 / (2 ^ J) ^ K := by
        rw [Nat.succ_mul, pow_add, ← pow_mul]
        field_simp
      rw [e]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) h2 K)

theorem sum_decay_le_dyadic (K : ℕ) {X : ℝ} (hX : 0 < X) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hf0 : f 0 = 0) (M J : ℕ) (hJ : (M : ℝ) ≤ 2 ^ J * X) :
    ∑ n ∈ Finset.range M, f n / (1 + (n : ℝ) / X) ^ K
      ≤ ∑ j ∈ Finset.range (J + 1),
          (2 : ℝ) ^ K / 2 ^ (j * K) * ∑ n ∈ Finset.Icc 1 ⌊(2 : ℝ) ^ j * X⌋₊, f n := by
  calc ∑ n ∈ Finset.range M, f n / (1 + (n : ℝ) / X) ^ K
      ≤ ∑ n ∈ Finset.range M, ∑ j ∈ Finset.range (J + 1),
          if (n : ℝ) ≤ 2 ^ j * X then (2 : ℝ) ^ K / 2 ^ (j * K) * f n else 0 := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hnJ : (n : ℝ) ≤ 2 ^ J * X :=
          le_trans (by exact_mod_cast (Finset.mem_range.mp hn).le) hJ
        have h1 := mul_le_mul_of_nonneg_left (decay_le_dyadic K hX n J hnJ) (hf n)
        rw [Finset.mul_sum, mul_one_div] at h1
        refine h1.trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
        split_ifs
        · ring
        · ring
    _ = ∑ j ∈ Finset.range (J + 1), ∑ n ∈ Finset.range M,
          if (n : ℝ) ≤ 2 ^ j * X then (2 : ℝ) ^ K / 2 ^ (j * K) * f n else 0 := Finset.sum_comm
    _ ≤ ∑ j ∈ Finset.range (J + 1),
          (2 : ℝ) ^ K / 2 ^ (j * K) * ∑ n ∈ Finset.Icc 1 ⌊(2 : ℝ) ^ j * X⌋₊, f n := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hc : (0 : ℝ) ≤ 2 ^ K / 2 ^ (j * K) := by positivity
        rw [Finset.mul_sum, ← Finset.sum_filter,
          ← Finset.sum_erase _ (a := 0) (by rw [hf0, mul_zero])]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_)
          fun n _ _ => mul_nonneg hc (hf n)
        obtain ⟨hn0, hn1⟩ := Finset.mem_erase.mp hn
        have hn2 := (Finset.mem_filter.mp hn1).2
        exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn0, Nat.le_floor hn2⟩

theorem log_floor_two_pow_mul_le {X : ℝ} (hX : 0 < X) (j : ℕ) :
    Real.log (⌊(2 : ℝ) ^ j * X⌋₊ : ℝ) ≤ j + |Real.log X| := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rcases Nat.eq_zero_or_pos ⌊(2 : ℝ) ^ j * X⌋₊ with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact add_nonneg hj (abs_nonneg _)
  · have hpos : (0 : ℝ) < 2 ^ j * X := by positivity
    have h1 : (⌊(2 : ℝ) ^ j * X⌋₊ : ℝ) ≤ 2 ^ j * X := Nat.floor_le hpos.le
    have h2 : Real.log (⌊(2 : ℝ) ^ j * X⌋₊ : ℝ) ≤ Real.log (2 ^ j * X) :=
      Real.log_le_log (by exact_mod_cast h) h1
    have h3 : Real.log ((2 : ℝ) ^ j * X) = j * Real.log 2 + Real.log X := by
      rw [Real.log_mul (by positivity) hX.ne', Real.log_pow]
    have h4 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h5 : (j : ℝ) * Real.log 2 ≤ j := by nlinarith
    have h6 := le_abs_self (Real.log X)
    linarith

theorem DB.sum_range_decay_le {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (h : DB s B a) (hB : 0 ≤ B) (K : ℕ)
    {X : ℝ} (hX : 0 < X) (M J : ℕ) (hJ : (M : ℝ) ≤ 2 ^ J * X) :
    ∑ n ∈ Finset.range M, |a n| / (1 + (n : ℝ) / X) ^ K
      ≤ ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ K / 2 ^ (j * K) *
          (B * (2 ^ j * X) * ((1 + (j : ℝ)) * (1 + |Real.log X|)) ^ (2 * s)) := by
  refine (sum_decay_le_dyadic K hX (fun n => |a n|) (fun n => abs_nonneg _)
    (by simp [h.zero]) M J hJ).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  have hpos : (0 : ℝ) < 2 ^ j * X := by positivity
  have hN : (⌊(2 : ℝ) ^ j * X⌋₊ : ℝ) ≤ 2 ^ j * X := Nat.floor_le hpos.le
  have hlog := log_floor_two_pow_mul_le hX j
  have hL0 := one_add_log_natCast_nonneg ⌊(2 : ℝ) ^ j * X⌋₊
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hlog' : 1 + Real.log (⌊(2 : ℝ) ^ j * X⌋₊ : ℝ) ≤ (1 + (j : ℝ)) * (1 + |Real.log X|) := by
    nlinarith [mul_nonneg hj (abs_nonneg (Real.log X))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ n ∈ Finset.Icc 1 ⌊(2 : ℝ) ^ j * X⌋₊, |a n|
      ≤ B * (⌊(2 : ℝ) ^ j * X⌋₊ : ℝ) * (1 + Real.log (⌊(2 : ℝ) ^ j * X⌋₊ : ℝ)) ^ (2 * s) :=
        h.sum_abs_le hB _
    _ ≤ B * (2 ^ j * X) * ((1 + (j : ℝ)) * (1 + |Real.log X|)) ^ (2 * s) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hN hB) (pow_le_pow_left₀ hL0 hlog' _)
          (pow_nonneg hL0 _) (mul_nonneg hB hpos.le)

theorem DB.summable_decay {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (h : DB s B a) {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℕ => |a n| / (1 + c * n) ^ 2 := by
  have hB : 0 ≤ B := h.nonneg
  have hX : 0 < 1 / c := by positivity
  have hS : Summable fun j : ℕ => (1 + (j : ℝ)) ^ (2 * s) * (1 / 2 : ℝ) ^ j := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (2 * s) (r := 1 / 2)
      (by rw [Real.norm_eq_abs, abs_of_nonneg (by norm_num)]; norm_num)
    have h2 := ((summable_nat_add_iff 1).mpr h1).mul_left 2
    refine h2.congr fun j => ?_
    rw [pow_succ]
    push_cast
    ring
  have e : (fun n : ℕ => |a n| / (1 + c * n) ^ 2)
      = fun n : ℕ => |a n| / (1 + (n : ℝ) / (1 / c)) ^ 2 := by
    funext n
    rw [div_div_eq_mul_div, div_one, mul_comm (n : ℝ) c]
  rw [e]
  refine summable_of_sum_range_le
    (c := 4 * B * (1 / c) * (1 + |Real.log (1 / c)|) ^ (2 * s)
      * ∑' j : ℕ, (1 + (j : ℝ)) ^ (2 * s) * (1 / 2 : ℝ) ^ j)
    (fun n => by positivity) fun M => ?_
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt ((M : ℝ) / (1 / c)) one_lt_two
  have hJ' : (M : ℝ) ≤ 2 ^ J * (1 / c) := by
    rw [div_lt_iff₀ hX] at hJ
    exact hJ.le
  refine (h.sum_range_decay_le hB 2 hX M J hJ').trans ?_
  calc ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ 2 / 2 ^ (j * 2) *
        (B * (2 ^ j * (1 / c)) * ((1 + (j : ℝ)) * (1 + |Real.log (1 / c)|)) ^ (2 * s))
      = (4 * B * (1 / c) * (1 + |Real.log (1 / c)|) ^ (2 * s))
          * ∑ j ∈ Finset.range (J + 1), (1 + (j : ℝ)) ^ (2 * s) * (1 / 2 : ℝ) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow, pow_mul, one_div, one_div, inv_pow]
        field_simp
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (hS.sum_le_tsum _ fun j _ => by positivity) (by positivity)

theorem DB.tsum_decay_le (s : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ) (a : ℕ → ℝ), 0 ≤ B → DB s B a →
    ∀ X : ℝ, 1 ≤ X → ∑' n : ℕ, |a n| / (1 + n / X) ^ (2 * s + 2)
      ≤ C * B * X * (1 + Real.log X) ^ (2 * s) := by
  refine ⟨2 ^ (2 * s + 3), by positivity, fun B a hB h X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX
  refine Real.tsum_le_of_sum_range_le (fun n => by positivity) fun M => ?_
  have hJ : (M : ℝ) ≤ 2 ^ M * X := by
    have h1 : (M : ℝ) ≤ 2 ^ M := by exact_mod_cast (Nat.lt_two_pow_self (n := M)).le
    have h2 : (0 : ℝ) ≤ 2 ^ M := by positivity
    nlinarith
  refine (h.sum_range_decay_le hB (2 * s + 2) hX0 M M hJ).trans ?_
  rw [abs_of_nonneg hlogX]
  have hLX : 0 ≤ 1 + Real.log X := by linarith
  calc ∑ j ∈ Finset.range (M + 1), (2 : ℝ) ^ (2 * s + 2) / 2 ^ (j * (2 * s + 2)) *
        (B * (2 ^ j * X) * ((1 + (j : ℝ)) * (1 + Real.log X)) ^ (2 * s))
      ≤ ∑ j ∈ Finset.range (M + 1),
          (2 ^ (2 * s + 2) * B * X * (1 + Real.log X) ^ (2 * s)) * (1 / 2 : ℝ) ^ j := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hj : 1 + (j : ℝ) ≤ 2 ^ j := by
          have := Nat.lt_two_pow_self (n := j)
          exact_mod_cast (by omega : 1 + j ≤ 2 ^ j)
        have hj0 : (0 : ℝ) ≤ 1 + (j : ℝ) := by positivity
        have hpow : ((1 + (j : ℝ)) * (1 + Real.log X)) ^ (2 * s)
            ≤ ((2 : ℝ) ^ j) ^ (2 * s) * (1 + Real.log X) ^ (2 * s) := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hj0 hj _) (pow_nonneg hLX _)
        have e : (2 : ℝ) ^ (j * (2 * s + 2)) = ((2 : ℝ) ^ j) ^ (2 * s) * 2 ^ j * 2 ^ j := by
          have e' : j * (2 * s + 2) = j * (2 * s) + j + j := by ring
          rw [e', pow_add, pow_add, pow_mul]
        calc (2 : ℝ) ^ (2 * s + 2) / 2 ^ (j * (2 * s + 2)) *
              (B * (2 ^ j * X) * ((1 + (j : ℝ)) * (1 + Real.log X)) ^ (2 * s))
            ≤ (2 : ℝ) ^ (2 * s + 2) / 2 ^ (j * (2 * s + 2)) *
              (B * (2 ^ j * X) * (((2 : ℝ) ^ j) ^ (2 * s) * (1 + Real.log X) ^ (2 * s))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hpow (mul_nonneg hB (by positivity))) (by positivity)
          _ = (2 ^ (2 * s + 2) * B * X * (1 + Real.log X) ^ (2 * s)) * (1 / 2 : ℝ) ^ j := by
              rw [e, one_div, inv_pow]
              field_simp
    _ = (2 ^ (2 * s + 2) * B * X * (1 + Real.log X) ^ (2 * s))
          * ∑ j ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ j := by rw [Finset.mul_sum]
    _ ≤ (2 ^ (2 * s + 2) * B * X * (1 + Real.log X) ^ (2 * s)) * 2 :=
        mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
    _ = 2 ^ (2 * s + 3) * B * X * (1 + Real.log X) ^ (2 * s) := by ring

end BHB.Arith
end
end Src_BHB_Arith_Divisor
