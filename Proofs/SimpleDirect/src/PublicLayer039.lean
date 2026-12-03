/- Public analytic layer from Kristian Muri Knausgård's Lean development "A formal proof, assuming the
   Riemann hypothesis, that at least 85.669% of the zeros of the Riemann zeta function are distinct"
   (28 November 2026, Apache-2.0), split by source section into modules for separate compilation.
   NOTICE.md reproduces the original notice and credits and records the one modified line.
   Redistributed by Michael Devine, mike@circumjovial.com, https://circumjovial.com
   SPDX-License-Identifier: Apache-2.0 -/
import PublicLayer038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section Src_Distinct67_WPA_Pointwise

open MeasureTheory Filter Complex Matrix
open scoped BigOperators Real ComplexOrder

noncomputable section

namespace Distinct67

namespace WPA

variable {ν : ℕ}

theorem isHermitian_ccStar (W : Fin ν → Window) : (ccStar W).IsHermitian :=
  (Matrix.posSemidef_vecMulVec_self_star (cvec W)).isHermitian

theorem Mfull_isHermitian (W : Fin ν → Window) {ψ T : ℝ} (hψ : 0 < ψ) (hT : 1 < T)
    (ρ : Zeta23.zetaZeroConfig.carrier) : (Mfull W ψ T ρ).IsHermitian := by
  have h := (matrix_ineq_i_aux W hψ hT ρ).2.isHermitian
  have h2 := (isHermitian_ccStar W).smul (k := ((Zeta23.zeroMult ρ : ℕ) : ℂ)) (by simp [IsSelfAdjoint])
  have := h.add h2
  simpa using this

def Emat (W : Fin ν → Window) (ψ T : ℝ) (lam : ℝ) (ρ : ℂ) : Matrix (Fin ν) (Fin ν) ℂ :=
  Matrix.of fun j k => Mfull W ψ T ρ j k - ((lam : ℂ) * Gmat W ψ j k - Jwin W ψ T j k ρ - star (Jwin W ψ T k j ρ))

theorem Emat_isHermitian (W : Fin ν → Window) {ψ T : ℝ} (hψ : 0 < ψ) (hT : 1 < T) (lam : ℝ)
    (ρ : Zeta23.zetaZeroConfig.carrier) : (Emat W ψ T lam ρ).IsHermitian := by
  have hM := Mfull_isHermitian W hψ hT ρ
  have hG := (Gmat_posSemidef W hψ).isHermitian
  ext j k
  simp only [Emat, Matrix.conjTranspose_apply, Matrix.of_apply, star_sub, star_mul',
    Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  have h1 : (starRingEnd ℂ) (Mfull W ψ T ρ k j) = Mfull W ψ T ρ j k := by
    have := congrFun (congrFun hM j) k
    rwa [Matrix.conjTranspose_apply] at this
  have h2 : (starRingEnd ℂ) (Gmat W ψ k j) = Gmat W ψ j k := by
    have := congrFun (congrFun hG j) k
    rwa [Matrix.conjTranspose_apply] at this
  rw [h1, h2]
  ring

theorem Mo_psd_of (W : Fin ν → Window) {ψ T : ℝ} (hψ : 0 < ψ) (hT : 1 < T)
    (ρ : Zeta23.zetaZeroConfig.carrier) {μ : ℕ} (hμ : μ ≤ Zeta23.zeroMult ρ) (lam δ : ℝ)
    (hδ : max (lam - 1) 0 * (∑ j, ∑ k, ‖Gmat W ψ j k‖) + ∑ j, ∑ k, ‖Emat W ψ T lam ρ j k‖ ≤ δ) :
    (Mo W ψ T ρ - (μ : ℂ) • ccStar W + (δ : ℂ) • (1 : Matrix (Fin ν) (Fin ν) ℂ)).PosSemidef := by
  set cG := ∑ j, ∑ k, ‖Gmat W ψ j k‖
  set cE := ∑ j, ∑ k, ‖Emat W ψ T lam ρ j k‖
  have h1 := (matrix_ineq_i_aux W hψ hT ρ).2
  have h2 : (((Zeta23.zeroMult ρ - μ : ℕ) : ℂ) • ccStar W).PosSemidef :=
    (Matrix.posSemidef_vecMulVec_self_star (cvec W)).smul (by positivity)
  have h3 := posSemidef_smul_add (Gmat W ψ) (Gmat_posSemidef W hψ) (1 - lam)
  have h4 := posSemidef_add_sumNorm (-Emat W ψ T lam ρ) (Emat_isHermitian W hψ hT lam ρ).neg
  have h5 : (((δ - max (lam - 1) 0 * cG - cE : ℝ) : ℂ) • (1 : Matrix (Fin ν) (Fin ν) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by
      have : 0 ≤ δ - max (lam - 1) 0 * cG - cE := by linarith
      exact_mod_cast this)
  have hcE : ∑ j, ∑ k, ‖(-Emat W ψ T lam ρ) j k‖ = cE := by simp [cE]
  rw [hcE] at h4
  have hmax : max (-(1 - lam)) 0 = max (lam - 1) 0 := by ring_nf
  rw [hmax] at h3
  change ((((1 - lam : ℝ) : ℂ) • Gmat W ψ + ((max (lam - 1) 0 * cG : ℝ) : ℂ) •
    (1 : Matrix (Fin ν) (Fin ν) ℂ)).PosSemidef) at h3
  have hsum := (((h1.add h2).add h3).add h4).add h5
  convert hsum using 1
  ext j k
  simp only [Mo, Emat, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    Matrix.neg_apply]
  rw [Nat.cast_sub hμ]
  push_cast
  ring

end WPA

end Distinct67
end
end Src_Distinct67_WPA_Pointwise

section Src_Distinct67_WPA_ZeroSums

open MeasureTheory Filter
open scoped BigOperators Real

noncomputable section

namespace Distinct67

namespace WPA

theorem localCount : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ (t : ℝ) (s : Finset Zeta23.zetaZeroConfig.carrier),
    (∀ z ∈ s, t < (z : ℂ).im ∧ (z : ℂ).im ≤ t + 1) →
      ∑ z ∈ s, (Zeta23.zeroMult (z : ℂ) : ℝ) ≤ A₀ * Real.log (|t| + 3) := by
  obtain ⟨A₀, hA₀, hloc⟩ := Zeta23.RvM.zetaZeroConfig_local_count
  have h := Zeta23.Tail.LocalCount.ofWindowCount Zeta23.zetaZeroConfig hA₀ hloc
  refine ⟨A₀, hA₀, fun t s hs => ?_⟩
  have := h.window t s hs
  simpa [Zeta23.zetaZeroConfig_mult] using this

theorem count_le : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ (Y : ℝ), 0 ≤ Y → ∀ s : Finset Zeta23.zetaZeroConfig.carrier,
    (∀ z ∈ s, |(z : ℂ).im| ≤ Y) →
      ∑ z ∈ s, (Zeta23.zeroMult (z : ℂ) : ℝ) ≤ (2 * Y + 5) * A₀ * Real.log (Y + 5) := by
  classical
  obtain ⟨A₀, hA₀, hloc⟩ := localCount
  refine ⟨A₀, hA₀, fun Y hY s hs => ?_⟩
  set N : ℕ := ⌈Y⌉₊ + 1
  have hNY : (N : ℝ) ≤ Y + 2 := by
    simp only [N]; push_cast; linarith [Nat.ceil_lt_add_one hY]
  set key : Zeta23.zetaZeroConfig.carrier → ℤ := fun z => ⌈(z : ℂ).im⌉ - 1
  have hkey : ∀ z ∈ s, key z ∈ Finset.Icc (-(N : ℤ)) N := by
    intro z hz
    have h1 := abs_le.mp (hs z hz)
    simp only [key, Finset.mem_Icc]
    constructor
    · have : (-(N : ℤ) : ℝ) ≤ (⌈(z : ℂ).im⌉ : ℝ) - 1 := by
        have := Int.le_ceil (z : ℂ).im
        push_cast; simp only [N]; push_cast
        linarith [Nat.le_ceil Y]
      exact_mod_cast this
    · have h2 : ⌈(z : ℂ).im⌉ ≤ ⌈Y⌉ := Int.ceil_le_ceil h1.2
      have h3 : ⌈Y⌉ ≤ (⌈Y⌉₊ : ℤ) := by
        rw [Int.ceil_le]; push_cast; exact Nat.le_ceil Y
      simp only [N]; push_cast; omega
  rw [← Finset.sum_fiberwise_of_maps_to hkey]
  calc ∑ k ∈ Finset.Icc (-(N : ℤ)) N, ∑ z ∈ s with key z = k, (Zeta23.zeroMult (z : ℂ) : ℝ)
      ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, A₀ * Real.log (Y + 5) := by
        refine Finset.sum_le_sum fun k hk => ?_
        refine (hloc k _ fun z hz => ?_).trans ?_
        · simp only [Finset.mem_filter] at hz
          rw [← hz.2]
          simp only [key]
          push_cast
          constructor
          · linarith [Int.ceil_lt_add_one (z : ℂ).im]
          · linarith [Int.le_ceil (z : ℂ).im]
        · refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by linarith)
          have hk' := Finset.mem_Icc.mp hk
          have : |(k : ℝ)| ≤ N := by
            rw [abs_le]; constructor <;> [exact_mod_cast hk'.1; exact_mod_cast hk'.2]
          linarith
    _ = ((2 * N + 1 : ℕ) : ℝ) * (A₀ * Real.log (Y + 5)) := by
        rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
        congr 1
        have : (N : ℤ) + 1 - -(N : ℤ) = ((2 * N + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [this, Int.toNat_natCast]
    _ ≤ (2 * Y + 5) * A₀ * Real.log (Y + 5) := by
        have hl : 0 ≤ Real.log (Y + 5) := Real.log_nonneg (by linarith)
        push_cast
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ A₀) hl]

theorem sum_cw_le (hRH : RiemannHypothesis) (w : TMA.HeightWeight) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ s : Finset Zeta23.zetaZeroConfig.carrier,
      ∑ z ∈ s, TMA.cw w.h T z ≤ C * T * Real.log T := by
  refine ⟨(|w.kap1| + 1) / (2 * π), by positivity, ?_⟩
  filter_upwards [Distinct855.mass hRH w 1 one_pos, eventually_ge_atTop (1 : ℝ)] with T ⟨v, hv, hb⟩ hT s
  have hcw : ∀ z : Zeta23.zetaZeroConfig.carrier, 0 ≤ TMA.cw w.h T z := fun z =>
    mul_nonneg (Nat.cast_nonneg _) (w.h_nonneg _)
  refine (sum_le_hasSum s (fun z _ => hcw z) hv).trans ?_
  have hD := dsc_nonneg_of_one_le hT
  have : v ≤ (w.kap1 + 1) * TMA.Dsc T := by
    have := (abs_le.mp hb).2; nlinarith
  refine this.trans ?_
  unfold TMA.Dsc
  have hL := Real.log_nonneg hT
  have : (w.kap1 + 1) * (T * Real.log T / (2 * π)) ≤ (|w.kap1| + 1) * (T * Real.log T / (2 * π)) :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self w.kap1]) (by positivity)
  refine this.trans (le_of_eq ?_)
  ring

theorem h_small' (w : TMA.HeightWeight) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |x| ≤ 1 → w.h x ≤ B * x ^ 2 := by
  obtain ⟨B, hB⟩ := w.h_small
  refine ⟨max B 0, le_max_right _ _, fun x hx => (hB x hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)

theorem h_large (w : TMA.HeightWeight) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x ≠ 0 → w.h x ≤ C / x ^ 2 := by
  refine ⟨∫ u, ‖deriv (deriv w.k) u‖, integral_nonneg fun _ => norm_nonneg _, fun x hx => ?_⟩
  have h := Zeta23.norm_paperFT_mul_sq_le w.k_contDiff w.k_supp (x : ℂ)
  rw [w.h_eq x, Complex.ofReal_im, abs_zero, zero_mul, Real.exp_zero, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (w.h_nonneg x), Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  rw [le_div_iff₀ (by positivity)]
  exact h

theorem summable_sq_geom : Summable fun j : ℕ => ((j : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ j := by
  have hr : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hr
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have h0 := summable_pow_mul_geometric_of_norm_lt_one 0 hr
  refine ((h2.add (h1.mul_left 2)).add h0).congr fun j => ?_
  simp only [pow_one, pow_zero, one_mul]
  ring

theorem dyadic_tail (w : TMA.HeightWeight) {Ch : ℝ} (hCh : 0 ≤ Ch)
    (hh : ∀ x : ℝ, x ≠ 0 → w.h x ≤ Ch / x ^ 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {T CQ : ℝ}, 3 ≤ T → 0 ≤ CQ → ∀ Q : Zeta23.zetaZeroConfig.carrier → ℝ,
      (∀ z, 0 ≤ Q z) →
      (∀ U ≥ T, ∀ s : Finset Zeta23.zetaZeroConfig.carrier, (∀ z ∈ s, U ≤ |(z : ℂ).im| ∧ |(z : ℂ).im| ≤ 2 * U) →
        ∑ z ∈ s, (Zeta23.zeroMult (z : ℂ) : ℝ) * Q z ≤ CQ * U * Real.log U) →
      ∀ s : Finset Zeta23.zetaZeroConfig.carrier, (∀ z ∈ s, 2 * π * T < |(z : ℂ).im|) →
        ∑ z ∈ s, TMA.cw w.h T z * (Q z * (Real.log (|(z : ℂ).im| / (2 * π)) / Real.log T - 1)) ≤
          K * Ch * CQ * T := by
  classical
  set S₂ := ∑' j : ℕ, ((j : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ j
  have hS₂ : 0 ≤ S₂ := tsum_nonneg fun j => by positivity
  refine ⟨S₂, hS₂, fun {T CQ} hT hCQ Q hQ hmean s hs => ?_⟩
  have hT0 : 0 < T := by linarith
  have hL1 : 1 ≤ Real.log T := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hT
    have h3 : 1 < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]; have := Real.exp_one_lt_d9; linarith
    linarith
  set L := Real.log T
  have h2π : 0 < 2 * π := by positivity
  set y : Zeta23.zetaZeroConfig.carrier → ℝ := fun z => |(z : ℂ).im| / (2 * π * T)
  set jz : Zeta23.zetaZeroConfig.carrier → ℕ := fun z => Nat.log 2 ⌊y z⌋₊
  have hy1 : ∀ z ∈ s, 1 < y z := fun z hz => by
    simp only [y]; rw [lt_div_iff₀ (by positivity), one_mul]; exact hs z hz
  have hfl : ∀ z ∈ s, ⌊y z⌋₊ ≠ 0 := fun z hz => by
    have := hy1 z hz
    exact Nat.pos_iff_ne_zero.mp (Nat.floor_pos.mpr this.le)
  have hlow : ∀ z ∈ s, (2 : ℝ) ^ jz z ≤ y z := fun z hz => by
    have h1 := Nat.pow_log_le_self 2 (hfl z hz)
    have h2 : (2 : ℝ) ^ jz z ≤ (⌊y z⌋₊ : ℝ) := by exact_mod_cast h1
    exact h2.trans (Nat.floor_le (by linarith [hy1 z hz]))
  have hup : ∀ z ∈ s, y z < 2 ^ (jz z + 1) := fun z hz => by
    have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊y z⌋₊
    have h2 : (⌊y z⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (jz z + 1) := by exact_mod_cast h1
    linarith [Nat.lt_floor_add_one (y z)]
  set U : ℕ → ℝ := fun j => 2 ^ j * (2 * π * T)
  have hU0 : ∀ j, 0 < U j := fun j => by positivity
  have hUT : ∀ j, T ≤ U j := fun j => by
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h2 : T ≤ 2 * π * T := by nlinarith [Real.pi_gt_three]
    exact h2.trans (le_mul_of_one_le_left (by positivity) h1)

  have hblock : ∀ j ∈ s.image jz, ∑ z ∈ s with jz z = j,
      TMA.cw w.h T z * (Q z * (Real.log (|(z : ℂ).im| / (2 * π)) / L - 1)) ≤
        Ch * CQ * T * (((j : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ j) := by
    intro j _
    set F := s.filter (fun z => jz z = j)
    have hFs : ∀ z ∈ F, U j ≤ |(z : ℂ).im| ∧ |(z : ℂ).im| ≤ 2 * U j := by
      intro z hz
      simp only [F, Finset.mem_filter] at hz
      obtain ⟨hz, rfl⟩ := hz
      have h1 := hlow z hz
      have h2 := hup z hz
      simp only [y] at h1 h2
      rw [le_div_iff₀ (by positivity)] at h1
      rw [div_lt_iff₀ (by positivity)] at h2
      simp only [U]
      constructor
      · linarith
      · rw [pow_succ] at h2; linarith
    have hm := hmean (U j) (hUT j) F hFs
    have hpt : ∀ z ∈ F, TMA.cw w.h T z * (Q z * (Real.log (|(z : ℂ).im| / (2 * π)) / L - 1)) ≤
        (Zeta23.zeroMult (z : ℂ) : ℝ) * Q z * (Ch * T ^ 2 / U j ^ 2 * (((j : ℝ) + 1) * Real.log 2 / L)) := by
      intro z hz
      have ⟨h1, h2⟩ := hFs z hz
      simp only [F, Finset.mem_filter] at hz
      obtain ⟨hzs, hj⟩ := hz
      have hγ0 : 0 < |(z : ℂ).im| := lt_of_lt_of_le (hU0 j) h1

      have hlam : Real.log (|(z : ℂ).im| / (2 * π)) / L - 1 = Real.log (y z) / L := by
        simp only [y]
        rw [div_sub_one (by linarith), Real.log_div hγ0.ne' (by positivity),
          Real.log_div hγ0.ne' (by positivity), Real.log_mul (by positivity) hT0.ne']
        ring
      have hlog : Real.log (y z) ≤ ((j : ℝ) + 1) * Real.log 2 := by
        have := Real.log_le_log (by linarith [hy1 z hzs]) (le_of_lt (hup z hzs))
        rw [Real.log_pow, hj] at this
        push_cast at this
        linarith
      have hlam0 : 0 ≤ Real.log (y z) / L := div_nonneg (Real.log_nonneg (hy1 z hzs).le) (by linarith)

      have hcw : TMA.cw w.h T z ≤ (Zeta23.zeroMult (z : ℂ) : ℝ) * (Ch * T ^ 2 / U j ^ 2) := by
        unfold TMA.cw
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hx : (z : ℂ).im / T ≠ 0 := div_ne_zero (fun h => by rw [h, abs_zero] at hγ0; linarith) hT0.ne'
        refine (hh _ hx).trans ?_
        rw [div_pow, div_div_eq_mul_div]
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        have : U j ^ 2 ≤ ((z : ℂ).im) ^ 2 := by
          rw [← sq_abs (z : ℂ).im]; exact pow_le_pow_left₀ (hU0 j).le h1 2
        exact this
      rw [hlam]
      have hQz := hQ z
      have hcw0 : 0 ≤ TMA.cw w.h T z := mul_nonneg (Nat.cast_nonneg _) (w.h_nonneg _)
      calc TMA.cw w.h T z * (Q z * (Real.log (y z) / L))
          ≤ (Zeta23.zeroMult (z : ℂ) : ℝ) * (Ch * T ^ 2 / U j ^ 2) * (Q z * (((j : ℝ) + 1) * Real.log 2 / L)) := by
            gcongr
        _ = _ := by ring
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right hm (by positivity)).trans ?_

    have hlogU : Real.log (U j) ≤ ((j : ℝ) + 1) * (L + 2) := by
      simp only [U]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_mul (by positivity) hT0.ne']
      have hl2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      have hl2π : Real.log (2 * π) ≤ 2 := by
        rw [Real.log_le_iff_le_exp h2π]
        have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have := Real.exp_one_gt_d9
        rw [he]; nlinarith [Real.pi_lt_d2]
      have hl20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith
    have hl2 : Real.log 2 * 3 ≤ 2 * π := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); nlinarith [Real.pi_gt_three]
    have hUj : U j = 2 ^ j * (2 * π * T) := rfl
    have h2j : (0 : ℝ) < 2 ^ j := by positivity
    have hhalf : (1 / 2 : ℝ) ^ j = 1 / 2 ^ j := by rw [one_div_pow]
    rw [hhalf]
    have hpos : 0 < U j := hU0 j
    have hlU0 : 0 ≤ Real.log (U j) := Real.log_nonneg (by linarith [hUT j])
    calc CQ * U j * Real.log (U j) * (Ch * T ^ 2 / U j ^ 2 * (((j : ℝ) + 1) * Real.log 2 / L))
        = Ch * CQ * T ^ 2 * ((j : ℝ) + 1) * Real.log 2 * Real.log (U j) / (U j * L) := by
          field_simp
      _ ≤ Ch * CQ * T ^ 2 * ((j : ℝ) + 1) * Real.log 2 * (((j : ℝ) + 1) * (L + 2)) / (U j * L) := by
          gcongr
      _ ≤ Ch * CQ * T * (((j : ℝ) + 1) ^ 2 * (1 / 2 ^ j)) := by
          have hL2 : L + 2 ≤ 3 * L := by linarith
          have hA : 0 ≤ Ch * CQ * T ^ 2 * ((j : ℝ) + 1) ^ 2 := by positivity
          have : Real.log 2 * (L + 2) ≤ 2 * π * L := by nlinarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
          have e : Ch * CQ * T * (((j : ℝ) + 1) ^ 2 * (1 / 2 ^ j)) * (U j * L) =
              (Ch * CQ * T ^ 2 * ((j : ℝ) + 1) ^ 2) * (2 * π * L) := by rw [hUj]; field_simp
          have e' : Ch * CQ * T ^ 2 * ((j : ℝ) + 1) * Real.log 2 * (((j : ℝ) + 1) * (L + 2)) =
              (Ch * CQ * T ^ 2 * ((j : ℝ) + 1) ^ 2) * (Real.log 2 * (L + 2)) := by ring
          rw [div_le_iff₀ (by positivity), e, e']
          exact mul_le_mul_of_nonneg_left this hA
  rw [← Finset.sum_fiberwise_of_maps_to (fun z hz => Finset.mem_image_of_mem jz hz)]
  refine (Finset.sum_le_sum hblock).trans ?_
  rw [← Finset.mul_sum]
  calc Ch * CQ * T * ∑ j ∈ s.image jz, ((j : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ j ≤ Ch * CQ * T * S₂ :=
        mul_le_mul_of_nonneg_left (summable_sq_geom.sum_le_tsum _ fun j _ => by positivity) (by positivity)
    _ = S₂ * Ch * CQ * T := by ring

end WPA

end Distinct67
end
end Src_Distinct67_WPA_ZeroSums

section Src_Distinct67_WPB_FlatEuler

open scoped BigOperators

noncomputable section

namespace Distinct67.WPB.FL

def fw (c : ℕ → ℝ) (n : ℕ) : ℝ := (∏ p ∈ n.primeFactors, c p) / n

theorem fw_one (c : ℕ → ℝ) : fw c 1 = 1 := by simp [fw]

theorem fw_mul (c : ℕ → ℝ) {m n : ℕ} (h : m.Coprime n) : fw c (m * n) = fw c m * fw c n := by
  unfold fw
  rw [h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors, Nat.cast_mul, mul_div_mul_comm]

theorem fw_nonneg {c : ℕ → ℝ} (hc : ∀ p, 0 ≤ c p) (n : ℕ) : 0 ≤ fw c n :=
  div_nonneg (Finset.prod_nonneg fun p _ => hc p) (Nat.cast_nonneg n)

theorem fw_prime_pow (c : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    fw c (p ^ e) = if e = 0 then 1 else c p * ((p:ℝ)⁻¹) ^ e := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp [fw]
  · rw [if_neg he.ne', fw, Nat.primeFactors_prime_pow he.ne' hp, Finset.prod_singleton, Nat.cast_pow,
      inv_pow, div_eq_mul_inv]

theorem hasSum_fw_prime_pow (c : ℕ → ℝ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun e => fw c (p ^ e)) (1 + c p / ((p:ℝ) - 1)) := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hr0 : 0 ≤ (p:ℝ)⁻¹ := by positivity
  have hr1 : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hg := hasSum_geometric_of_lt_one hr0 hr1
  have key : (fun e => fw c (p ^ e)) =
      fun e => c p * ((p:ℝ)⁻¹) ^ e + (if e = 0 then 1 - c p else 0) := by
    funext e; rw [fw_prime_pow c hp]; split_ifs with he <;> simp [he]
  rw [key]
  have := (hg.mul_left (c p)).add (hasSum_ite_eq 0 (1 - c p))
  have hp0 : (p:ℝ) ≠ 0 := by positivity
  have hp1 : (p:ℝ) - 1 ≠ 0 := by linarith
  have h1r : (1 - (p:ℝ)⁻¹) = ((p:ℝ) - 1) / p := by field_simp
  have hv : 1 + c p / ((p:ℝ) - 1) = c p * (1 - (p:ℝ)⁻¹)⁻¹ + (1 - c p) := by
    rw [h1r, inv_div]
    field_simp
    ring
  rw [hv]
  exact this

theorem summable_norm_fw_prime_pow {c : ℕ → ℝ} (hc : ∀ p, 0 ≤ c p) {p : ℕ} (hp : p.Prime) :
    Summable (fun e : ℕ => ‖fw c (p ^ e)‖) :=
  (hasSum_fw_prime_pow c hp).summable.congr fun _ => (Real.norm_of_nonneg (fw_nonneg hc _)).symm

theorem sum_fw_le {c : ℕ → ℝ} (hc : ∀ p, 0 ≤ c p) (X : ℕ) (s : Finset ℕ)
    (hs : ∀ p, p.Prime → p ≤ X → p ∈ s) :
    ∑ n ∈ Finset.Icc 1 X, fw c n ≤ ∏ p ∈ s with p.Prime, (1 + c p / ((p:ℝ) - 1)) := by
  classical
  obtain ⟨-, hS⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f := fw c) (fw_one c) (fun h => fw_mul c h) (fun hp => summable_norm_fw_prime_pow hc hp) s
  have hprod : ∏ p ∈ s with p.Prime, ∑' e : ℕ, fw c (p ^ e) =
      ∏ p ∈ s with p.Prime, (1 + c p / ((p:ℝ) - 1)) :=
    Finset.prod_congr rfl fun p hp => (hasSum_fw_prime_pow c (Finset.mem_filter.mp hp).2).tsum_eq
  rw [hprod] at hS
  have hmem : ∀ n ∈ Finset.Icc 1 X, n ∈ Nat.factoredNumbers s := by
    intro n hn
    obtain ⟨h1, hX⟩ := Finset.mem_Icc.mp hn
    refine Nat.mem_factoredNumbers.mpr ⟨by omega, fun p hp => ?_⟩
    exact hs p (Nat.prime_of_mem_primeFactorsList hp)
      ((Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactorsList hp)).trans hX)
  rw [← Finset.sum_subtype_of_mem (fw c) hmem]
  exact sum_le_hasSum _ (fun i _ => fw_nonneg hc _) hS

def cupd (c : ℕ → ℝ) (p : ℕ) (q : ℕ) : ℝ := if q = p then 1 else c q

theorem cupd_nonneg {c : ℕ → ℝ} (hc : ∀ p, 0 ≤ c p) (p q : ℕ) : 0 ≤ cupd c p q := by
  unfold cupd; split_ifs
  · exact zero_le_one
  · exact hc q

theorem fw_sq_mul (c : ℕ → ℝ) {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : k ≠ 0) :
    fw c (p * p * k) = c p / ((p:ℝ) * p) * fw (cupd c p) k := by
  classical
  have hp0 : p ≠ 0 := hp.ne_zero
  have hpf : (p * p * k).primeFactors = insert p k.primeFactors := by
    rw [Nat.primeFactors_mul (mul_ne_zero hp0 hp0) hk, Nat.primeFactors_mul hp0 hp0, hp.primeFactors,
      Finset.union_idempotent, Finset.insert_eq]
  have h1 : ∏ q ∈ (p * p * k).primeFactors, c q = c p * ∏ q ∈ k.primeFactors.erase p, c q := by
    rw [hpf, ← Finset.mul_prod_erase (insert p k.primeFactors) c (Finset.mem_insert_self p _),
      Finset.erase_insert_eq_erase]
  have h2 : ∏ q ∈ k.primeFactors, cupd c p q = ∏ q ∈ k.primeFactors.erase p, c q := by
    rw [← Finset.prod_erase k.primeFactors (f := cupd c p) (a := p) (by simp [cupd])]
    exact Finset.prod_congr rfl fun q hq => by simp [cupd, Finset.ne_of_mem_erase hq]
  unfold fw
  rw [h1, h2, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm]

theorem prod_cupd_le {c : ℕ → ℝ} (hc : ∀ p, 0 ≤ c p) (s : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    ∏ q ∈ s with q.Prime, (1 + cupd c p q / ((q:ℝ) - 1)) ≤
      (p:ℝ) / ((p:ℝ) - 1) * ∏ q ∈ s with q.Prime, (1 + c q / ((q:ℝ) - 1)) := by
  classical
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hr1 : 1 ≤ (p:ℝ) / ((p:ℝ) - 1) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hfac : ∀ q ∈ s.filter Nat.Prime, (1 + cupd c p q / ((q:ℝ) - 1)) ≤
      (1 + c q / ((q:ℝ) - 1)) * (if q = p then (p:ℝ) / ((p:ℝ) - 1) else 1) := by
    intro q hq
    have hq2 : (2:ℝ) ≤ q := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
    by_cases hqp : q = p
    · subst hqp
      simp only [cupd, if_true]
      have hcq : 0 ≤ c q / ((q:ℝ) - 1) := div_nonneg (hc q) (by linarith)
      have e1 : 1 + 1 / ((q:ℝ) - 1) = (q:ℝ) / ((q:ℝ) - 1) := by
        field_simp [show (q:ℝ) - 1 ≠ 0 by linarith]; ring
      rw [e1]
      nlinarith
    · simp [cupd, hqp]
  calc ∏ q ∈ s with q.Prime, (1 + cupd c p q / ((q:ℝ) - 1))
      ≤ ∏ q ∈ s with q.Prime, ((1 + c q / ((q:ℝ) - 1)) * (if q = p then (p:ℝ) / ((p:ℝ) - 1) else 1)) := by
        refine Finset.prod_le_prod (fun q hq => ?_) hfac
        have hq2 : (2:ℝ) ≤ q := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
        have := div_nonneg (cupd_nonneg hc p q) (show (0:ℝ) ≤ (q:ℝ) - 1 by linarith)
        linarith
    _ = (∏ q ∈ s with q.Prime, (1 + c q / ((q:ℝ) - 1))) *
          ∏ q ∈ s with q.Prime, (if q = p then (p:ℝ) / ((p:ℝ) - 1) else 1) := Finset.prod_mul_distrib
    _ ≤ (∏ q ∈ s with q.Prime, (1 + c q / ((q:ℝ) - 1))) * ((p:ℝ) / ((p:ℝ) - 1)) := by
        apply mul_le_mul_of_nonneg_left
        · rw [Finset.prod_ite_eq']; split_ifs
          · exact le_rfl
          · exact hr1
        · refine Finset.prod_nonneg fun q hq => ?_
          have hq2 : (2:ℝ) ≤ q := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
          have := div_nonneg (hc q) (show (0:ℝ) ≤ (q:ℝ) - 1 by linarith)
          linarith
    _ = _ := mul_comm _ _

end Distinct67.WPB.FL
end
end Src_Distinct67_WPB_FlatEuler

section Src_Distinct67_WPB_Flat

open scoped BigOperators

noncomputable section

namespace Distinct67.WPB

namespace FL

open LowBand.MertensAux

def K0 : ℝ := 1 + (KM + 2 * KU) / Real.log 2

theorem un_nonneg {T : ℝ} (hT : 2 ≤ T) (n : ℕ) : 0 ≤ un T n :=
  div_nonneg (Real.log_natCast_nonneg n) (Real.log_pos (by linarith)).le

theorem prime_PU {T : ℝ} {q : ℕ} (hq : q ∈ PU T) : q.Prime := (Finset.mem_filter.mp hq).2

theorem prod_un_le {T : ℝ} (hT : 2 ≤ T) :
    ∏ p ∈ PU T with p.Prime, (1 + un T p / ((p:ℝ) - 1)) ≤ Real.exp K0 := by
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hterm : ∀ p ∈ PU T, 0 ≤ un T p / ((p:ℝ) - 1) := by
    intro p hp
    have : (2:ℝ) ≤ p := by exact_mod_cast (prime_PU hp).two_le
    exact div_nonneg (un_nonneg hT p) (by linarith)
  calc ∏ p ∈ PU T with p.Prime, (1 + un T p / ((p:ℝ) - 1))
      ≤ ∏ p ∈ PU T with p.Prime, Real.exp (un T p / ((p:ℝ) - 1)) := by
        refine Finset.prod_le_prod (fun p hp => ?_) (fun p _ => ?_)
        · linarith [hterm p (Finset.mem_filter.mp hp).1]
        · linarith [Real.add_one_le_exp (un T p / ((p:ℝ) - 1))]
    _ = Real.exp (∑ p ∈ PU T with p.Prime, un T p / ((p:ℝ) - 1)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp K0 := by
        apply Real.exp_le_exp.mpr
        have hKM := KM_pos
        have hKU := KU_nonneg
        have hsub : ∑ p ∈ PU T with p.Prime, un T p / ((p:ℝ) - 1) ≤ ∑ p ∈ PU T, un T p / ((p:ℝ) - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p hp _ => hterm p hp)
        have heq : ∑ p ∈ PU T, un T p / ((p:ℝ) - 1) =
            (∑ p ∈ PU T, Real.log p / ((p:ℝ) - 1)) / Real.log T := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun p _ => by unfold un; ring
        have hM := sum_w_le (z := T) (by linarith)
        have h1 : (∑ p ∈ PU T, Real.log p / ((p:ℝ) - 1)) / Real.log T ≤
            (Real.log T + KM + 2 * KU) / Real.log T := div_le_div_of_nonneg_right hM hlogT.le
        have h2 : (Real.log T + KM + 2 * KU) / Real.log T = 1 + (KM + 2 * KU) / Real.log T := by
          field_simp; ring
        have h3 : (KM + 2 * KU) / Real.log T ≤ (KM + 2 * KU) / Real.log 2 :=
          div_le_div_of_nonneg_left (by linarith) hlog2 hle
        unfold K0
        linarith

theorem mem_PU_of_le {T : ℝ} (hT : 2 ≤ T) {X : ℕ} (hX : (X:ℝ) ≤ T) :
    ∀ p, p.Prime → p ≤ X → p ∈ PU T := fun p hp hpX =>
  (mem_PU (by linarith)).mpr ⟨hp, le_trans (by exact_mod_cast hpX) hX⟩

theorem sum_dvd_sq_le {T : ℝ} (hT : 2 ≤ T) {X : ℕ} (hX : (X:ℝ) ≤ T) {p : ℕ} (hp : p.Prime) :
    ∑ n ∈ Finset.Icc 1 X, (if p * p ∣ n then fw (un T) n else 0) ≤
      Real.log p / ((p:ℝ) * ((p:ℝ) - 1)) * (Real.exp K0 / Real.log T) := by
  classical
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hc := un_nonneg hT
  have hpp : 0 < p * p := Nat.mul_pos hp.pos hp.pos
  rw [← Finset.sum_filter]
  have hsub : (Finset.Icc 1 X).filter (fun n => p * p ∣ n) ⊆ (Finset.Icc 1 X).image (fun k => p * p * k) := by
    intro n hn
    obtain ⟨hn, hd⟩ := Finset.mem_filter.mp hn
    obtain ⟨h1, hnX⟩ := Finset.mem_Icc.mp hn
    refine Finset.mem_image.mpr ⟨n / (p * p), Finset.mem_Icc.mpr ⟨?_, ?_⟩, Nat.mul_div_cancel' hd⟩
    · rcases Nat.eq_zero_or_pos (n / (p * p)) with h | h
      · have := Nat.mul_div_cancel' hd; rw [h, mul_zero] at this; omega
      · exact h
    · exact (Nat.div_le_self n _).trans hnX
  have hinj : Set.InjOn (fun k => p * p * k) (Finset.Icc 1 X : Set ℕ) :=
    fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hpp h
  calc ∑ n ∈ (Finset.Icc 1 X).filter (fun n => p * p ∣ n), fw (un T) n
      ≤ ∑ n ∈ (Finset.Icc 1 X).image (fun k => p * p * k), fw (un T) n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => fw_nonneg hc n)
    _ = ∑ k ∈ Finset.Icc 1 X, fw (un T) (p * p * k) := Finset.sum_image hinj
    _ = ∑ k ∈ Finset.Icc 1 X, un T p / ((p:ℝ) * p) * fw (cupd (un T) p) k :=
        Finset.sum_congr rfl fun k hk =>
          fw_sq_mul (un T) hp (by have := (Finset.mem_Icc.mp hk).1; omega)
    _ = un T p / ((p:ℝ) * p) * ∑ k ∈ Finset.Icc 1 X, fw (cupd (un T) p) k := by rw [Finset.mul_sum]
    _ ≤ un T p / ((p:ℝ) * p) * ((p:ℝ) / ((p:ℝ) - 1) * Real.exp K0) := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg (hc p) (by positivity))
        calc ∑ k ∈ Finset.Icc 1 X, fw (cupd (un T) p) k
            ≤ ∏ q ∈ PU T with q.Prime, (1 + cupd (un T) p q / ((q:ℝ) - 1)) :=
              sum_fw_le (cupd_nonneg hc p) X (PU T) (mem_PU_of_le hT hX)
          _ ≤ (p:ℝ) / ((p:ℝ) - 1) * ∏ q ∈ PU T with q.Prime, (1 + un T q / ((q:ℝ) - 1)) :=
              prod_cupd_le hc (PU T) hp
          _ ≤ (p:ℝ) / ((p:ℝ) - 1) * Real.exp K0 :=
              mul_le_mul_of_nonneg_left (prod_un_le hT) (div_nonneg (by linarith) (by linarith))
    _ = Real.log p / ((p:ℝ) * ((p:ℝ) - 1)) * (Real.exp K0 / Real.log T) := by
        unfold un
        have hp0 : (p:ℝ) ≠ 0 := by positivity
        have hp1 : (p:ℝ) - 1 ≠ 0 := by linarith
        field_simp

end FL

open FL LowBand.MertensAux

theorem flat_sum : ∃ B : ℝ, ∀ T : ℝ, 2 ≤ T → ∀ X : ℕ, (X : ℝ) ≤ T →
    ∑ n ∈ Finset.Icc 1 X, (∏ p ∈ n.primeFactors, un T p) / n ≤ B := by
  refine ⟨Real.exp K0, fun T hT X hX => ?_⟩
  exact (sum_fw_le (un_nonneg hT) X (PU T) (mem_PU_of_le hT hX)).trans (prod_un_le hT)

theorem flat_sum_nonsq : ∃ B : ℝ, ∀ T : ℝ, 2 ≤ T → ∀ X : ℕ, (X : ℝ) ≤ T →
    ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Squarefree n), (∏ p ∈ n.primeFactors, un T p) / n ≤
      B / Real.log T := by
  classical
  refine ⟨2 * KU * Real.exp K0, fun T hT X hX => ?_⟩
  have hc := un_nonneg hT
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hP : ∀ q ∈ PU T, q.Prime := fun q hq => prime_PU hq

  have hpt : ∀ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Squarefree n),
      fw (un T) n ≤ ∑ p ∈ PU T, (if p * p ∣ n then fw (un T) n else 0) := by
    intro n hn
    obtain ⟨hn, hsq⟩ := Finset.mem_filter.mp hn
    obtain ⟨h1, hnX⟩ := Finset.mem_Icc.mp hn
    rw [Nat.squarefree_iff_prime_squarefree] at hsq
    push Not at hsq
    obtain ⟨p, hp, hd⟩ := hsq
    have hpn : p ≤ n := (Nat.le_mul_of_pos_right p hp.pos).trans (Nat.le_of_dvd (by omega) hd)
    have hmem : p ∈ PU T := mem_PU_of_le hT hX p hp (hpn.trans hnX)
    have := Finset.single_le_sum (f := fun p => if p * p ∣ n then fw (un T) n else 0)
      (fun q _ => by split_ifs <;> first | exact fw_nonneg hc n | exact le_rfl) hmem
    simpa [hd] using this
  calc ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Squarefree n), (∏ p ∈ n.primeFactors, un T p) / n
      = ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Squarefree n), fw (un T) n := rfl
    _ ≤ ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Squarefree n),
          ∑ p ∈ PU T, (if p * p ∣ n then fw (un T) n else 0) := Finset.sum_le_sum hpt
    _ ≤ ∑ n ∈ Finset.Icc 1 X, ∑ p ∈ PU T, (if p * p ∣ n then fw (un T) n else 0) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ => ?_
        exact Finset.sum_nonneg fun p _ => by split_ifs <;> first | exact fw_nonneg hc n | exact le_rfl
    _ = ∑ p ∈ PU T, ∑ n ∈ Finset.Icc 1 X, (if p * p ∣ n then fw (un T) n else 0) := Finset.sum_comm
    _ ≤ ∑ p ∈ PU T, Real.log p / ((p:ℝ) * ((p:ℝ) - 1)) * (Real.exp K0 / Real.log T) :=
        Finset.sum_le_sum fun p hp => sum_dvd_sq_le hT hX (hP p hp)
    _ = (∑ p ∈ PU T, Real.log p / ((p:ℝ) * ((p:ℝ) - 1))) * (Real.exp K0 / Real.log T) := by
        rw [Finset.sum_mul]
    _ ≤ 2 * KU * (Real.exp K0 / Real.log T) :=
        mul_le_mul_of_nonneg_right (sum_prime_aux_le (PU T) hP) (div_nonneg (Real.exp_pos _).le hlogT.le)
    _ = 2 * KU * Real.exp K0 / Real.log T := by ring

end Distinct67.WPB
end
end Src_Distinct67_WPB_Flat

section Src_Distinct67_WPB_WordAF

open scoped BigOperators

noncomputable section

namespace Distinct67.WPB

def letterCoef (ψ T : ℝ) : Letter → ℕ → ℝ
  | Letter.J σ h, n => if n ∈ Finset.Icc 1 ⌊T ^ (ψ * h)⌋₊ then
      ArithmeticFunction.vonMangoldt n * (ψ⁻¹ * σ (un T n / ψ)) / Real.log T else 0
  | Letter.A d K h, n => ∑ p ∈ (primeTuples d (T ^ (ψ * h))).filter (fun p => ∏ i, p i = n),
      (∏ i, un T (p i)) * (ψ⁻¹ ^ d * K (fun i => un T (p i) / ψ))

theorem letterCoef_zero (ψ T : ℝ) (L : Letter) : letterCoef ψ T L 0 = 0 := by
  cases L with
  | J σ h => simp [letterCoef]
  | A d K h =>
    simp only [letterCoef]
    refine Finset.sum_eq_zero fun p hp => ?_
    exfalso
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    have hmem := (Finset.mem_filter.mp hp1).1
    rw [Fintype.mem_piFinset] at hmem
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hp2
    have := (Finset.mem_filter.mp (hmem i)).1
    simp [hi] at this

def letterAF (ψ T : ℝ) (L : Letter) : ArithmeticFunction ℝ := ⟨letterCoef ψ T L, letterCoef_zero ψ T L⟩

@[simp] theorem letterAF_apply (ψ T : ℝ) (L : Letter) (n : ℕ) : letterAF ψ T L n = letterCoef ψ T L n := rfl

def wordAF (ψ T : ℝ) (W : Word) : ArithmeticFunction ℝ := (W.map (letterAF ψ T)).prod

@[simp] theorem wordAF_zero (ψ T : ℝ) : wordAF ψ T 0 = 1 := by simp [wordAF]

theorem wordAF_cons (ψ T : ℝ) (L : Letter) (W : Word) :
    wordAF ψ T (L ::ₘ W) = letterAF ψ T L * wordAF ψ T W := by
  simp [wordAF, Multiset.map_cons, Multiset.prod_cons]

def letterDeg : Letter → ℕ
  | Letter.J _ _ => 1
  | Letter.A d _ _ => d

def wordDeg (W : Word) : ℕ := (W.map letterDeg).sum

@[simp] theorem wordDeg_zero : wordDeg 0 = 0 := by simp [wordDeg]

theorem wordDeg_cons (L : Letter) (W : Word) : wordDeg (L ::ₘ W) = letterDeg L + wordDeg W := by
  simp [wordDeg]

end Distinct67.WPB
end
end Src_Distinct67_WPB_WordAF

section Src_Distinct67_WPB_WordEval

open scoped BigOperators

noncomputable section

namespace Distinct67.WPB.WE

open Distinct67 Distinct67.WPB

def dsum (f : ArithmeticFunction ℝ) (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, ((f n : ℝ) : ℂ) * (n : ℂ) ^ (-s)

theorem dsum_mul (a b : ArithmeticFunction ℝ) (N₁ N₂ N : ℕ) (s : ℂ)
    (ha : ∀ n, a n ≠ 0 → n ≤ N₁) (hb : ∀ n, b n ≠ 0 → n ≤ N₂) (hN : N₁ * N₂ ≤ N) :
    dsum a N₁ s * dsum b N₂ s = dsum (a * b) N s := by
  classical
  unfold dsum
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hmaps : ∀ x ∈ Finset.Icc 1 N₁ ×ˢ Finset.Icc 1 N₂, (fun x : ℕ × ℕ => x.1 * x.2) x ∈ Finset.Icc 1 N := by
    intro x hx
    simp only [Finset.mem_product, Finset.mem_Icc] at hx
    simp only [Finset.mem_Icc]
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    exact (Nat.mul_le_mul hx.1.2 hx.2.2).trans hN
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
  rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Finset.sum_mul]
  calc ∑ x ∈ (Finset.Icc 1 N₁ ×ˢ Finset.Icc 1 N₂).filter (fun x : ℕ × ℕ => x.1 * x.2 = k),
          ((a x.1 : ℂ) * (x.1 : ℂ) ^ (-s)) * ((b x.2 : ℂ) * (x.2 : ℂ) ^ (-s))
        = ∑ x ∈ k.divisorsAntidiagonal,
          ((a x.1 : ℂ) * (x.1 : ℂ) ^ (-s)) * ((b x.2 : ℂ) * (x.2 : ℂ) ^ (-s)) := by
          apply Finset.sum_subset
          · intro x hx
            simp only [Finset.mem_filter] at hx
            rw [Nat.mem_divisorsAntidiagonal]
            exact ⟨hx.2, hk0⟩
          · intro x hx hx'
            have hx1 := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hx
            have hx2 := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hx
            rw [Nat.mem_divisorsAntidiagonal] at hx
            by_cases h1 : a x.1 = 0
            · simp [h1]
            by_cases h2 : b x.2 = 0
            · simp [h2]
            exfalso
            apply hx'
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
            exact ⟨⟨⟨by omega, ha _ h1⟩, ⟨by omega, hb _ h2⟩⟩, hx.1⟩
      _ = ∑ x ∈ k.divisorsAntidiagonal, ((a x.1 * b x.2 : ℝ) : ℂ) * (k : ℂ) ^ (-s) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Nat.mem_divisorsAntidiagonal] at hx
          rw [← hx.1, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
          push_cast
          ring

theorem mem_primeTuples {d : ℕ} {X : ℝ} {p : Fin d → ℕ} (hp : p ∈ primeTuples d X) :
    (∀ i, (p i).Prime) ∧ StrictMono p ∧ ((∏ i, p i : ℕ) : ℝ) ≤ X := by
  unfold primeTuples at hp
  rw [Finset.mem_filter, Fintype.mem_piFinset] at hp
  exact ⟨fun i => (Finset.mem_filter.mp (hp.1 i)).2, hp.2.1, hp.2.2⟩

theorem prod_primes_pos {d : ℕ} {p : Fin d → ℕ} (hp : ∀ i, (p i).Prime) : 0 < ∏ i, p i :=
  Finset.prod_pos fun i _ => (hp i).pos

theorem letter_eval_eq (ψ T : ℝ) (L : Letter) (s : ℂ) :
    L.eval ψ T s = dsum (letterAF ψ T L) ⌊T ^ (ψ * L.len)⌋₊ s := by
  cases L with
  | J σ h =>
    simp only [Letter.eval, dsum, letterAF_apply, letterCoef, Letter.len]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [if_pos hn]
  | A d K h =>
    simp only [Letter.eval, dsum, letterAF_apply, letterCoef, Letter.len]
    have hmaps : ∀ p ∈ primeTuples d (T ^ (ψ * h)), (fun p : Fin d → ℕ => ∏ i, p i) p ∈
        Finset.Icc 1 ⌊T ^ (ψ * h)⌋₊ := by
      intro p hp
      obtain ⟨hpr, -, hle⟩ := mem_primeTuples hp
      exact Finset.mem_Icc.mpr ⟨prod_primes_pos hpr, Nat.le_floor hle⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2]

theorem letterAF_support (ψ T : ℝ) (hT : 1 < T) (L : Letter) (n : ℕ) (hn : letterAF ψ T L n ≠ 0) :
    1 ≤ n ∧ (n : ℝ) ≤ T ^ (ψ * L.len) := by
  cases L with
  | J σ h =>
    simp only [letterAF_apply, letterCoef, Letter.len] at hn ⊢
    by_cases hmem : n ∈ Finset.Icc 1 ⌊T ^ (ψ * h)⌋₊
    · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hmem
      refine ⟨h1, ?_⟩
      have h0 : 0 ≤ T ^ (ψ * h) := Real.rpow_nonneg (by linarith) _
      exact (Nat.cast_le.mpr h2).trans (Nat.floor_le h0)
    · rw [if_neg hmem] at hn
      exact absurd rfl hn
  | A d K h =>
    simp only [letterAF_apply, letterCoef, Letter.len] at hn ⊢
    obtain ⟨p, hp, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpr, -, hle⟩ := mem_primeTuples hp1
    rw [← hp2]
    exact ⟨prod_primes_pos hpr, hle⟩

theorem word_len_cons (L : Letter) (W : Word) : Word.len (L ::ₘ W) = L.len + W.len := by
  simp [Word.len]

theorem word_eval_cons (ψ T : ℝ) (s : ℂ) (L : Letter) (W : Word) :
    Word.eval ψ T s (L ::ₘ W) = L.eval ψ T s * W.eval ψ T s := by
  simp [Word.eval]

theorem wordAF_support' (ψ T : ℝ) (hT : 1 < T) (W : Word) :
    ∀ n, wordAF ψ T W n ≠ 0 → 1 ≤ n ∧ (n : ℝ) ≤ T ^ (ψ * W.len) := by
  induction W using Multiset.induction_on with
  | empty =>
    intro n hn
    simp only [wordAF_zero, ArithmeticFunction.one_apply] at hn
    have : n = 1 := by by_contra h; exact hn (if_neg h)
    subst this
    simp [Word.len]
  | cons L W ih =>
    intro n hn
    rw [wordAF_cons, ArithmeticFunction.mul_apply] at hn
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    have h1 := letterAF_support ψ T hT L x.1 (left_ne_zero_of_mul hne)
    have h2 := ih x.2 (right_ne_zero_of_mul hne)
    rw [Nat.mem_divisorsAntidiagonal] at hx
    rw [← hx.1, word_len_cons]
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    rw [Nat.cast_mul, mul_add, Real.rpow_add (by linarith)]
    exact mul_le_mul h1.2 h2.2 (Nat.cast_nonneg _) (Real.rpow_nonneg (by linarith) _)

theorem floor_mul_floor_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : ⌊x⌋₊ * ⌊y⌋₊ ≤ ⌊x * y⌋₊ := by
  apply Nat.le_floor
  push_cast
  exact mul_le_mul (Nat.floor_le hx) (Nat.floor_le hy) (Nat.cast_nonneg _) hx

theorem word_eval_eq' (ψ T : ℝ) (hT : 1 < T) (W : Word) (s : ℂ) :
    W.eval ψ T s = dsum (wordAF ψ T W) ⌊T ^ (ψ * W.len)⌋₊ s := by
  induction W using Multiset.induction_on with
  | empty =>
    simp [Word.eval, Word.len, dsum, ArithmeticFunction.one_apply]
  | cons L W ih =>
    rw [word_eval_cons, ih, letter_eval_eq, wordAF_cons]
    apply dsum_mul
    · intro n hn
      exact Nat.le_floor (letterAF_support ψ T hT L n hn).2
    · intro n hn
      exact Nat.le_floor (wordAF_support' ψ T hT W n hn).2
    · rw [word_len_cons, mul_add, Real.rpow_add (by linarith)]
      exact floor_mul_floor_le (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)

theorem range_eq_primeFactors {d : ℕ} {p : Fin d → ℕ} (hp : ∀ i, (p i).Prime) :
    Set.range p = ↑(∏ i, p i).primeFactors := by
  have hn : (∏ i, p i) ≠ 0 := (prod_primes_pos hp).ne'
  ext q
  simp only [Set.mem_range, Finset.mem_coe, Nat.mem_primeFactors_of_ne_zero hn]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨hp i, Finset.dvd_prod_of_mem _ (Finset.mem_univ i)⟩
  · rintro ⟨hq, hdvd⟩
    obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hdvd
    exact ⟨i, ((Nat.prime_dvd_prime_iff_eq hq (hp i)).mp hi).symm⟩

theorem letterAF_primeFactors (ψ T : ℝ) (L : Letter) (n : ℕ) (hn : letterAF ψ T L n ≠ 0) :
    n.primeFactors.card ≤ letterDeg L := by
  cases L with
  | J σ h =>
    simp only [letterAF_apply, letterCoef, letterDeg] at hn ⊢
    by_cases hmem : n ∈ Finset.Icc 1 ⌊T ^ (ψ * h)⌋₊
    · rw [if_pos hmem] at hn
      have hΛ : ArithmeticFunction.vonMangoldt n ≠ 0 := by
        intro h0; apply hn; rw [h0]; simp
      obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
      rw [Nat.primeFactors_prime_pow hk.ne' hp, Finset.card_singleton]
    · rw [if_neg hmem] at hn
      exact absurd rfl hn
  | A d K h =>
    simp only [letterAF_apply, letterCoef, letterDeg] at hn ⊢
    obtain ⟨p, hp, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpr, -, -⟩ := mem_primeTuples hp1
    rw [← hp2]
    have h := range_eq_primeFactors hpr
    rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image] at h
    rw [← Finset.coe_inj.mp h]
    exact Finset.card_image_le.trans (by simp)

theorem wordAF_primeFactors' (ψ T : ℝ) (W : Word) :
    ∀ n, wordAF ψ T W n ≠ 0 → n.primeFactors.card ≤ wordDeg W := by
  induction W using Multiset.induction_on with
  | empty =>
    intro n hn
    simp only [wordAF_zero, ArithmeticFunction.one_apply] at hn
    have : n = 1 := by by_contra h; exact hn (if_neg h)
    subst this
    simp
  | cons L W ih =>
    intro n hn
    rw [wordAF_cons, ArithmeticFunction.mul_apply] at hn
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    have h1 := letterAF_primeFactors ψ T L x.1 (left_ne_zero_of_mul hne)
    have h2 := ih x.2 (right_ne_zero_of_mul hne)
    have hx1 := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hx
    have hx2 := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hx
    rw [Nat.mem_divisorsAntidiagonal] at hx
    rw [← hx.1, Nat.primeFactors_mul hx1 hx2, wordDeg_cons]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)

theorem un_nonneg {T : ℝ} (hT : 1 < T) (p : ℕ) : 0 ≤ un T p :=
  div_nonneg (Real.log_natCast_nonneg p) (Real.log_pos hT).le

def B (T : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else ∏ p ∈ n.primeFactors, un T p, by simp⟩

theorem B_apply {T : ℝ} {n : ℕ} (hn : n ≠ 0) : B T n = ∏ p ∈ n.primeFactors, un T p := by
  show (if n = 0 then 0 else _) = _
  rw [if_neg hn]

theorem B_nonneg {T : ℝ} (hT : 1 < T) (n : ℕ) : 0 ≤ B T n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [B_apply hn]
    exact Finset.prod_nonneg fun p _ => un_nonneg hT p

theorem B_one (T : ℝ) : B T 1 = 1 := by
  rw [B_apply one_ne_zero]
  simp

theorem B_mult (T : ℝ) : (B T).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨B_one T, fun {m n} hm hn hmn => ?_⟩
  rw [B_apply (Nat.mul_ne_zero hm hn), B_apply hm, B_apply hn, Nat.Coprime.primeFactors_mul hmn,
    Finset.prod_union hmn.disjoint_primeFactors]

theorem B_prime_pow (T : ℝ) {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : j ≠ 0) : B T (p ^ j) = un T p := by
  rw [B_apply (pow_ne_zero _ hp.ne_zero), Nat.primeFactors_prime_pow hj hp, Finset.prod_singleton]

theorem BB_nonneg {T : ℝ} (hT : 1 < T) (n : ℕ) : 0 ≤ (B T * B T) n := by
  rw [ArithmeticFunction.mul_apply]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (B_nonneg hT _) (B_nonneg hT _)

theorem BB_prime_pow_le {T : ℝ} (hT : 1 < T) {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : k ≠ 0)
    (hle : ((p ^ k : ℕ) : ℝ) ≤ T) : (B T * B T) (p ^ k) ≤ 3 * un T p := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hu := un_nonneg hT p
  have hmu : ((m : ℝ) + 1) * un T p ≤ 1 := by
    unfold un
    rw [← mul_div_assoc, div_le_one (Real.log_pos hT)]
    have : ((m : ℝ) + 1) * Real.log p = Real.log ((p ^ (m + 1) : ℕ) : ℝ) := by
      push_cast
      rw [Real.log_pow]
      push_cast
      ring
    rw [this]
    exact Real.log_le_log (by exact_mod_cast pow_pos hp.pos _) hle
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun i j => B T i * B T j),
    Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ']
  have hmid : ∀ j ∈ Finset.range m,
      B T (p ^ (j + 1)) * B T (p ^ (m + 1) / p ^ (j + 1)) = un T p * un T p := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Nat.pow_div (by omega) hp.pos, B_prime_pow T hp (by omega), B_prime_pow T hp (by omega)]
  rw [Finset.sum_congr rfl hmid, Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_zero, Nat.div_one,
    Nat.div_self (pow_pos hp.pos _), B_one, B_prime_pow T hp (by omega)]
  nlinarith

theorem BB_le {T : ℝ} (hT : 1 < T) {n : ℕ} (hn : n ≠ 0) (hle : (n : ℝ) ≤ T) :
    (B T * B T) n ≤ 3 ^ n.primeFactors.card * B T n := by
  rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization _ ((B_mult T).mul (B_mult T)) hn,
    B_apply hn, Finsupp.prod, Nat.support_factorization, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro p _
    exact BB_nonneg hT _
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    apply BB_prime_pow_le hT hp'
    · exact (hp'.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)).ne'
    · exact (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.ordProj_dvd n p))).trans hle

theorem letter_bound (ψ : ℝ) (hψ : 0 < ψ) (L : Letter) (hL : L.Regular) :
    ∃ C, 0 ≤ C ∧ ∀ T, 1 < T → ∀ n, |letterAF ψ T L n| ≤ C * B T n := by
  cases L with
  | J σ h =>
    obtain ⟨-, -, hreg, -⟩ := hL
    obtain ⟨M, hM⟩ := hreg.bdd
    have hM' : ∀ x, |σ x| ≤ M := fun x => hM (fun _ => x)
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' 0)
    refine ⟨ψ⁻¹ * M, by positivity, fun T hT n => ?_⟩
    simp only [letterAF_apply, letterCoef]
    have hB := B_nonneg hT n
    split_ifs with hmem
    · by_cases hΛ : ArithmeticFunction.vonMangoldt n = 0
      · rw [hΛ]
        simp only [zero_mul, zero_div, abs_zero]
        positivity
      · obtain ⟨p, k, hp, hk, rfl⟩ :=
          (isPrimePow_nat_iff n).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
        rw [B_prime_pow T hp hk.ne', ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
          ArithmeticFunction.vonMangoldt_apply_prime hp]
        have hlogT := Real.log_pos hT
        have hlogp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
        rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hlogp, abs_of_pos hlogT, abs_of_pos (inv_pos.mpr hψ)]
        have hσ := hM' (un T (p ^ k) / ψ)
        have hu : 0 ≤ Real.log p / Real.log T := div_nonneg hlogp hlogT.le
        calc Real.log p * (ψ⁻¹ * |σ (un T (p ^ k) / ψ)|) / Real.log T
            = (Real.log p / Real.log T) * (ψ⁻¹ * |σ (un T (p ^ k) / ψ)|) := by ring
          _ ≤ (Real.log p / Real.log T) * (ψ⁻¹ * M) := by gcongr
          _ = ψ⁻¹ * M * un T p := by unfold un; ring
    · simp only [abs_zero]
      positivity
  | A d K h =>
    obtain ⟨-, -, -, hreg, -, -⟩ := hL
    obtain ⟨M, hM⟩ := hreg.bdd
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    refine ⟨ψ⁻¹ ^ d * M, by positivity, fun T hT n => ?_⟩
    simp only [letterAF_apply, letterCoef]
    have hB := B_nonneg hT n
    have hcard : ((primeTuples d (T ^ (ψ * h))).filter (fun p => ∏ i, p i = n)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro p hp q hq
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
      obtain ⟨hpr, hpm, -⟩ := mem_primeTuples hp1
      obtain ⟨hqr, hqm, -⟩ := mem_primeTuples hq1
      rw [← hpm.range_inj hqm, range_eq_primeFactors hpr, range_eq_primeFactors hqr, hp2, hq2]
    have hterm : ∀ p ∈ (primeTuples d (T ^ (ψ * h))).filter (fun p => ∏ i, p i = n),
        |(∏ i, un T (p i)) * (ψ⁻¹ ^ d * K (fun i => un T (p i) / ψ))| ≤ ψ⁻¹ ^ d * M * B T n := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpr, hpm, -⟩ := mem_primeTuples hp1
      have hn0 : n ≠ 0 := hp2 ▸ (prod_primes_pos hpr).ne'
      have hprod : ∏ i, un T (p i) = B T n := by
        rw [B_apply hn0, ← hp2]
        have h := range_eq_primeFactors hpr
        rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image] at h
        rw [← Finset.coe_inj.mp h, Finset.prod_image (fun i _ j _ hij => hpm.injective hij)]
      rw [hprod, abs_mul, abs_of_nonneg hB, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ψ⁻¹ ^ d)]
      have hK := hM (fun i => un T (p i) / ψ)
      calc B T n * (ψ⁻¹ ^ d * |K (fun i => un T (p i) / ψ)|) ≤ B T n * (ψ⁻¹ ^ d * M) := by gcongr
        _ = ψ⁻¹ ^ d * M * B T n := by ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hcard)

theorem letter_len_pos {L : Letter} (hL : L.Regular) : 0 < L.len := by
  cases L with
  | J σ h => exact hL.1
  | A d K h => exact hL.2.1

theorem word_len_nonneg {W : Word} (hW : W.Regular) : 0 ≤ W.len := by
  unfold Word.len
  apply Multiset.sum_nonneg
  intro x hx
  obtain ⟨L, hL, rfl⟩ := Multiset.mem_map.mp hx
  exact (letter_len_pos (hW L hL)).le

theorem word_bound (ψ : ℝ) (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) (W : Word) :
    W.Regular → W.len ≤ 1 → ∃ C, 0 ≤ C ∧ ∀ T, 1 < T → ∀ n, |wordAF ψ T W n| ≤ C * B T n := by
  induction W using Multiset.induction_on with
  | empty =>
    intro _ _
    refine ⟨1, zero_le_one, fun T hT n => ?_⟩
    simp only [wordAF_zero, ArithmeticFunction.one_apply]
    split_ifs with h
    · subst h
      rw [B_one]
      simp
    · rw [abs_zero, one_mul]
      exact B_nonneg hT n
  | cons L W ih =>
    intro hW hl
    have hL : L.Regular := hW L (Multiset.mem_cons_self L W)
    have hWs : Word.Regular W := fun L' hL' => hW L' (Multiset.mem_cons_of_mem hL')
    have hLpos : 0 < L.len := letter_len_pos hL
    have hWnn : 0 ≤ Word.len W := word_len_nonneg hWs
    have hl' := hl
    rw [word_len_cons] at hl'
    obtain ⟨CW, hCW, hWb⟩ := ih hWs (by linarith)
    obtain ⟨CL, hCL, hLb⟩ := letter_bound ψ hψ L hL
    refine ⟨CL * CW * 3 ^ wordDeg (L ::ₘ W), by positivity, fun T hT n => ?_⟩
    by_cases hn : wordAF ψ T (L ::ₘ W) n = 0
    · rw [hn, abs_zero]
      exact mul_nonneg (by positivity) (B_nonneg hT n)
    have hsupp := wordAF_support' ψ T hT (L ::ₘ W) n hn
    have hK1 := wordAF_primeFactors' ψ T (L ::ₘ W) n hn
    have hn0 : n ≠ 0 := by have := hsupp.1; omega
    have hnT : (n : ℝ) ≤ T := by
      refine hsupp.2.trans ?_
      have hexp : ψ * Word.len (L ::ₘ W) ≤ 1 := by
        rw [word_len_cons]
        calc ψ * (L.len + Word.len W) ≤ 1 * (L.len + Word.len W) := by gcongr
          _ ≤ 1 := by linarith
      calc T ^ (ψ * Word.len (L ::ₘ W)) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT.le hexp
        _ = T := Real.rpow_one T
    rw [wordAF_cons, ArithmeticFunction.mul_apply]
    calc |∑ x ∈ n.divisorsAntidiagonal, letterAF ψ T L x.1 * wordAF ψ T W x.2|
        ≤ ∑ x ∈ n.divisorsAntidiagonal, |letterAF ψ T L x.1 * wordAF ψ T W x.2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ n.divisorsAntidiagonal, (CL * B T x.1) * (CW * B T x.2) := by
          gcongr with x hx
          rw [abs_mul]
          exact mul_le_mul (hLb T hT x.1) (hWb T hT x.2) (abs_nonneg _) (mul_nonneg hCL (B_nonneg hT _))
      _ = CL * CW * (B T * B T) n := by
          rw [ArithmeticFunction.mul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ ≤ CL * CW * (3 ^ n.primeFactors.card * B T n) := by
          gcongr
          exact BB_le hT hn0 hnT
      _ ≤ CL * CW * 3 ^ wordDeg (L ::ₘ W) * B T n := by
          rw [← mul_assoc]
          have := B_nonneg hT n
          gcongr
          norm_num

end Distinct67.WPB.WE

namespace Distinct67.WPB

theorem wordAF_support (ψ T : ℝ) (hT : 1 < T) (W : Word) (n : ℕ) (hn : wordAF ψ T W n ≠ 0) :
    1 ≤ n ∧ (n : ℝ) ≤ T ^ (ψ * W.len) :=
  WE.wordAF_support' ψ T hT W n hn

theorem word_eval_eq (ψ T : ℝ) (hT : 1 < T) (W : Word) (s : ℂ) :
    W.eval ψ T s = ∑ n ∈ Finset.Icc 1 ⌊T ^ (ψ * W.len)⌋₊, ((wordAF ψ T W n : ℝ) : ℂ) * (n : ℂ) ^ (-s) :=
  WE.word_eval_eq' ψ T hT W s

theorem wordAF_primeFactors (ψ T : ℝ) (W : Word) (n : ℕ) (hn : wordAF ψ T W n ≠ 0) :
    n.primeFactors.card ≤ wordDeg W :=
  WE.wordAF_primeFactors' ψ T W n hn

theorem wordAF_bound (ψ : ℝ) (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) (W : Word) (hW : W.Regular) (hl : W.len ≤ 1) :
    ∃ C : ℝ, ∀ T : ℝ, 1 < T → ∀ n : ℕ, |wordAF ψ T W n| ≤ C * ∏ p ∈ n.primeFactors, un T p := by
  obtain ⟨C, hC, hb⟩ := WE.word_bound ψ hψ hψ1 W hW hl
  refine ⟨C, fun T hT n => ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using hC
  · rw [← WE.B_apply hn]
    exact hb T hT n

end Distinct67.WPB
end
end Src_Distinct67_WPB_WordEval

section Src_Distinct67_WPA_Localiser

open MeasureTheory Filter Complex
open scoped BigOperators Real

noncomputable section

namespace Distinct67

namespace WPA

theorem norm_cpow_neg_half' {n : ℕ} (hn : 0 < n) {s : ℂ} (hs : s.re = 1 / 2) :
    ‖(n : ℂ) ^ (-s)‖ = 1 / Real.sqrt n := by
  rw [Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re, hs, Real.sqrt_eq_rpow,
    Real.rpow_neg (Nat.cast_nonneg _), one_div, one_div]

theorem primeTuples_prod_injOn (d : ℕ) (X : ℝ) :
    Set.InjOn (fun p : Fin d → ℕ => ∏ i, p i) (primeTuples d X : Set (Fin d → ℕ)) := by
  classical
  intro p hp q hq hpq
  simp only at hpq
  simp only [Finset.mem_coe, primeTuples, Finset.mem_filter, Fintype.mem_piFinset] at hp hq
  have hpr : ∀ i, (p i).Prime := fun i => (hp.1 i).2
  have hqr : ∀ i, (q i).Prime := fun i => (hq.1 i).2
  have key : ∀ (a b : Fin d → ℕ), (∀ i, (a i).Prime) → (∀ i, (b i).Prime) → ∏ i, a i = ∏ i, b i →
      ∀ i, ∃ j, b j = a i := by
    intro a b ha hb hab i
    have h1 : a i ∣ ∏ j, b j := hab ▸ Finset.dvd_prod_of_mem a (Finset.mem_univ i)
    obtain ⟨j, -, hj⟩ := ((Nat.prime_iff.mp (ha i)).dvd_finsetProd_iff b).mp h1
    exact ⟨j, ((Nat.prime_dvd_prime_iff_eq (ha i) (hb j)).mp hj).symm⟩
  have himg : Finset.univ.image p = Finset.univ.image q := by
    ext r
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact key p q hpr hqr hpq i
    · rintro ⟨i, rfl⟩; exact key q p hqr hpr hpq.symm i
  have hcard : (Finset.univ.image p).card = d := by
    rw [Finset.card_image_of_injective _ hp.2.1.injective]; simp
  have e1 := Finset.orderEmbOfFin_unique hcard (fun x => Finset.mem_image_of_mem p (Finset.mem_univ x)) hp.2.1
  have e2 := Finset.orderEmbOfFin_unique hcard
    (fun x => himg ▸ Finset.mem_image_of_mem q (Finset.mem_univ x)) hq.2.1
  exact e1.trans e2.symm

theorem letter_bound {ℓ : Letter} (hℓ : ℓ.Regular) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ≥ 3, ∀ s : ℂ, s.re = 1 / 2 → ‖ℓ.eval ψ T s‖ ≤ C * T ^ (ψ * ℓ.len / 2) := by
  cases ℓ with
  | J σ h =>
    obtain ⟨h0, h1, hreg, -⟩ := hℓ
    obtain ⟨Cσ, hCσ⟩ := hreg.bdd
    refine ⟨ψ⁻¹ * max Cσ 0 * (2 * Real.log 4 + 16), by positivity, fun T hT s hs => ?_⟩
    have hT0 : 0 < T := by linarith
    have hL1 : 1 ≤ Real.log T := by
      rw [Real.le_log_iff_exp_le hT0]; have := Real.exp_one_lt_d9; linarith
    simp only [Letter.eval, Letter.len]
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ n ∈ Finset.Icc 1 ⌊T ^ (ψ * h)⌋₊,
        ‖((ArithmeticFunction.vonMangoldt n * (ψ⁻¹ * σ (un T n / ψ)) / Real.log T : ℝ) : ℂ) * (n : ℂ) ^ (-s)‖ ≤
          ψ⁻¹ * max Cσ 0 * (ArithmeticFunction.vonMangoldt n / Real.sqrt n) := by
      intro n hn
      have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
      rw [norm_mul, norm_cpow_neg_half' hn0 hs, Complex.norm_real, Real.norm_eq_abs]
      have hσ : |σ (un T n / ψ)| ≤ max Cσ 0 := (hCσ (fun _ => un T n / ψ)).trans (le_max_left _ _)
      have hΛ := (ArithmeticFunction.vonMangoldt_nonneg (n := n))
      rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hΛ, abs_of_pos (inv_pos.mpr hψ),
        abs_of_pos (by linarith : (0 : ℝ) < Real.log T)]
      have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn0)
      calc ArithmeticFunction.vonMangoldt n * (ψ⁻¹ * |σ (un T n / ψ)|) / Real.log T * (1 / Real.sqrt n)
          ≤ ArithmeticFunction.vonMangoldt n * (ψ⁻¹ * max Cσ 0) / 1 * (1 / Real.sqrt n) := by
            gcongr
        _ = _ := by ring
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    have hset : Finset.Icc 1 ⌊T ^ (ψ * h)⌋₊ = Finset.Ioc 0 ⌊T ^ (ψ * h)⌋₊ := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [hset]
    have hx : 1 ≤ T ^ (ψ * h) := Real.one_le_rpow (by linarith) (by positivity)
    have hch := Zeta23.Cheb.sum_vonMangoldt_div_sqrt_le hx
    have hsq : Real.sqrt (T ^ (ψ * h)) = T ^ (ψ * h / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0.le]; ring_nf
    rw [hsq] at hch
    calc ψ⁻¹ * max Cσ 0 * ∑ n ∈ Finset.Ioc 0 ⌊T ^ (ψ * h)⌋₊, ArithmeticFunction.vonMangoldt n / Real.sqrt n
        ≤ ψ⁻¹ * max Cσ 0 * ((2 * Real.log 4 + 16) * T ^ (ψ * h / 2)) :=
          mul_le_mul_of_nonneg_left hch (by positivity)
      _ = _ := by ring
  | A d K h =>
    obtain ⟨hd, h0, h1, hreg, -, -⟩ := hℓ
    obtain ⟨CK, hCK⟩ := hreg.bdd
    refine ⟨ψ⁻¹ ^ d * max CK 0 * 2, by positivity, fun T hT s hs => ?_⟩
    have hT0 : 0 < T := by linarith
    have hL : 0 < Real.log T := Real.log_pos (by linarith)
    simp only [Letter.eval, Letter.len]
    refine (norm_sum_le _ _).trans ?_
    set X := T ^ (ψ * h)
    have hX1 : 1 ≤ X := Real.one_le_rpow (by linarith) (by positivity)
    have hpt : ∀ p ∈ primeTuples d X, ‖(((∏ i, un T (p i)) * (ψ⁻¹ ^ d * K (fun i => un T (p i) / ψ)) : ℝ) : ℂ) *
        ((∏ i, p i : ℕ) : ℂ) ^ (-s)‖ ≤ ψ⁻¹ ^ d * max CK 0 * (1 / Real.sqrt (∏ i, p i : ℕ)) := by
      intro p hp
      simp only [primeTuples, Finset.mem_filter, Fintype.mem_piFinset] at hp
      have hpi : ∀ i, 1 ≤ p i ∧ (p i : ℝ) ≤ X := fun i => by
        have h := Finset.mem_Icc.mp (hp.1 i).1
        exact ⟨h.1, (Nat.cast_le.mpr h.2).trans (Nat.floor_le (by linarith))⟩
      have hprod0 : 0 < ∏ i, p i := Finset.prod_pos fun i _ => (hpi i).1
      rw [norm_mul, norm_cpow_neg_half' hprod0 hs, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
      have hu : |∏ i, un T (p i)| ≤ 1 := by
        rw [Finset.abs_prod]
        refine Finset.prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => ?_
        have hp1 : (1 : ℝ) ≤ p i := by exact_mod_cast (hpi i).1
        have hlog := Real.log_le_log (by linarith) (hpi i).2
        rw [Real.log_rpow hT0] at hlog
        unfold un
        rw [abs_div, abs_of_nonneg (Real.log_nonneg hp1), abs_of_pos hL, div_le_one hL]
        have hψh : ψ * h ≤ 1 := by nlinarith
        have := mul_le_mul_of_nonneg_right hψh hL.le
        linarith
      have hK : |ψ⁻¹ ^ d| * |K (fun i => un T (p i) / ψ)| ≤ ψ⁻¹ ^ d * max CK 0 := by
        rw [abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left ((hCK _).trans (le_max_left _ _)) (by positivity)
      calc |∏ i, un T (p i)| * (|ψ⁻¹ ^ d| * |K (fun i => un T (p i) / ψ)|) * (1 / Real.sqrt (∏ i, p i : ℕ))
          ≤ 1 * (ψ⁻¹ ^ d * max CK 0) * (1 / Real.sqrt (∏ i, p i : ℕ)) := by
            gcongr
        _ = _ := by ring
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    have himg : ∑ p ∈ primeTuples d X, 1 / Real.sqrt ((∏ i, p i : ℕ) : ℝ) ≤
        ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, 1 / Real.sqrt n := by
      rw [← Finset.sum_image (f := fun n : ℕ => 1 / Real.sqrt n) (primeTuples_prod_injOn d X)]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
      intro n hn
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
      simp only [primeTuples, Finset.mem_filter, Fintype.mem_piFinset] at hp
      rw [Finset.mem_Ioc]
      refine ⟨Finset.prod_pos fun i _ => (Finset.mem_Icc.mp (hp.1 i).1).1, ?_⟩
      exact Nat.le_floor hp.2.2
    have h2 := Zeta23.Cheb.sum_one_div_sqrt_le ⌊X⌋₊
    have h3 : Real.sqrt (⌊X⌋₊ : ℝ) ≤ T ^ (ψ * h / 2) := by
      rw [show T ^ (ψ * h / 2) = Real.sqrt X by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0.le]; ring_nf]
      exact Real.sqrt_le_sqrt (Nat.floor_le (by linarith))
    calc ψ⁻¹ ^ d * max CK 0 * ∑ p ∈ primeTuples d X, 1 / Real.sqrt ((∏ i, p i : ℕ) : ℝ)
        ≤ ψ⁻¹ ^ d * max CK 0 * (2 * T ^ (ψ * h / 2)) := by
          refine mul_le_mul_of_nonneg_left (himg.trans (h2.trans ?_)) (by positivity)
          linarith
      _ = _ := by ring

end WPA

theorem loc_sup {nL : ℕ} (L : Fin nL → Letter) (hL : ∀ i, (L i).Regular) {ψ : ℝ} (hψ : 0 < ψ)
    (hψ1 : ψ < 1) (p : MvPolynomial (Fin nL) ℝ) (hp : lpLenLE L p 1) :
    ∃ C T₀ : ℝ, 0 ≤ C ∧ ∀ T ≥ T₀, ∀ s : ℂ, s.re = 1 / 2 → ‖lpEval L ψ T s p‖ ≤ C * T ^ (ψ / 2) := by
  classical
  choose C hC0 hC using fun i => WPA.letter_bound (hL i) hψ hψ1.le
  have hCm : ∀ m : Fin nL →₀ ℕ, 0 ≤ ∏ i, C i ^ m i := fun m =>
    Finset.prod_nonneg fun i _ => pow_nonneg (hC0 i) _
  refine ⟨∑ m ∈ p.support, |p.coeff m| * ∏ i, C i ^ m i, 3,
    Finset.sum_nonneg fun m _ => mul_nonneg (abs_nonneg _) (hCm m), fun T hT s hs => ?_⟩
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hev : lpEval L ψ T s p = ∑ m ∈ p.support, ((p.coeff m : ℝ) : ℂ) *
      ∏ i, (L i).eval ψ T s ^ m i := by
    rw [lpEval, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    rfl
  rw [hev, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hlen : ∑ i, (m i : ℝ) * (L i).len ≤ 1 := hp m hm
  calc ∏ i, ‖(L i).eval ψ T s ^ m i‖ ≤ ∏ i, (C i * T ^ (ψ * (L i).len / 2)) ^ m i := by
        refine Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => ?_
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hC i T hT s hs) _
    _ = (∏ i, C i ^ m i) * T ^ (ψ / 2 * ∑ i, (m i : ℝ) * (L i).len) := by
        rw [Finset.mul_sum, Real.rpow_sum_of_pos hT0, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [mul_pow, ← Real.rpow_natCast (T ^ _), ← Real.rpow_mul hT0.le]
        congr 2; ring
    _ ≤ (∏ i, C i ^ m i) * T ^ (ψ / 2) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT1 ?_) (hCm m)
        have : 0 < ψ / 2 := by positivity
        nlinarith

namespace WPA

variable {nL : ℕ} (L : Fin nL → Letter)

theorem multiset_map_prod_toMultiset' {M : Type*} [CommMonoid M] (g : Fin nL → M) (m : Fin nL →₀ ℕ) :
    (m.toMultiset.map g).prod = m.prod fun i k => g i ^ k := by
  induction m using Finsupp.induction with
  | zero => simp
  | single_add i k f hi hk ih =>
    have hdisj : Disjoint (Finsupp.single i k).support f.support := by
      rw [Finsupp.support_single_ne_zero _ hk]
      simpa [Finset.disjoint_singleton_left] using hi
    rw [Finsupp.toMultiset_add, Multiset.map_add, Multiset.prod_add, ih,
      Finsupp.prod_add_index_of_disjoint hdisj]
    congr 1
    rw [Finsupp.prod_single_index (by simp)]
    simp [Finsupp.toMultiset_single, Multiset.map_nsmul, Multiset.prod_nsmul]

theorem monoWord_eval' (ψ T : ℝ) (s : ℂ) (m : Fin nL →₀ ℕ) :
    (monoWord L m).eval ψ T s = m.prod fun i k => (L i).eval ψ T s ^ k := by
  unfold Word.eval monoWord
  rw [Multiset.map_map]
  exact multiset_map_prod_toMultiset' (fun i => (L i).eval ψ T s) m

theorem monoWord_len' (m : Fin nL →₀ ℕ) : (monoWord L m).len = monoLen L m := by
  unfold Word.len monoWord monoLen
  rw [Multiset.map_map]
  induction m using Finsupp.induction with
  | zero => simp
  | single_add i k f hi hk ih =>
    rw [Finsupp.toMultiset_add, Multiset.map_add, Multiset.sum_add, ih]
    simp only [Finsupp.toMultiset_single, Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_singleton,
      Multiset.sum_singleton, Finsupp.coe_add, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [nsmul_eq_mul]
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ i) h

theorem lpEval_eq_sum' (ψ T : ℝ) (s : ℂ) (p : MvPolynomial (Fin nL) ℝ) :
    lpEval L ψ T s p = ∑ m ∈ p.support, ((p.coeff m : ℝ) : ℂ) * (monoWord L m).eval ψ T s := by
  conv_lhs => rw [p.as_sum]
  rw [lpEval, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, monoWord_eval']
  rfl

def locCoef (ψ T : ℝ) (p : MvPolynomial (Fin nL) ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ p.support, p.coeff m * WPB.wordAF ψ T (monoWord L m) n

theorem lpEval_eq_dsum {ψ T : ℝ} (hψ : 0 < ψ) (hT : 1 < T) (p : MvPolynomial (Fin nL) ℝ) (hp : lpLenLE L p 1)
    (s : ℂ) : lpEval L ψ T s p = ∑ n ∈ Finset.Icc 1 ⌊T ^ ψ⌋₊, ((locCoef L ψ T p n : ℝ) : ℂ) * (n : ℂ) ^ (-s) := by
  rw [lpEval_eq_sum']
  simp only [locCoef]
  push_cast
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [WPB.word_eval_eq ψ T hT, Finset.mul_sum]
  have hlen : (monoWord L m).len ≤ 1 := by rw [monoWord_len']; exact hp m hm
  have hsub : Finset.Icc 1 ⌊T ^ (ψ * (monoWord L m).len)⌋₊ ⊆ Finset.Icc 1 ⌊T ^ ψ⌋₊ := by
    have hle : T ^ (ψ * (monoWord L m).len) ≤ T ^ ψ := by
      calc T ^ (ψ * (monoWord L m).len) ≤ T ^ (ψ * 1) := by
            apply Real.rpow_le_rpow_of_exponent_le hT.le
            exact mul_le_mul_of_nonneg_left hlen hψ.le
        _ = T ^ ψ := by rw [mul_one]
    exact Finset.Icc_subset_Icc_right (Nat.floor_mono hle)
  refine (Finset.sum_subset hsub fun n hn hn' => ?_).trans (Finset.sum_congr rfl fun n _ => by ring)
  have h0 : WPB.wordAF ψ T (monoWord L m) n = 0 := by
    by_contra h
    have hs := WPB.wordAF_support ψ T hT _ n h
    exact hn' (Finset.mem_Icc.mpr ⟨hs.1, Nat.le_floor hs.2⟩)
  simp [h0]

theorem locCoef_bound (hL : ∀ i, (L i).Regular) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1)
    (p : MvPolynomial (Fin nL) ℝ) (hp : lpLenLE L p 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 < T → ∀ n : ℕ, |locCoef L ψ T p n| ≤ C * ∏ q ∈ n.primeFactors, un T q := by
  have hb : ∀ m ∈ p.support, ∃ C : ℝ, ∀ T : ℝ, 1 < T → ∀ n : ℕ,
      |WPB.wordAF ψ T (monoWord L m) n| ≤ C * ∏ q ∈ n.primeFactors, un T q := fun m hm =>
    WPB.wordAF_bound ψ hψ hψ1 _ (fun x hx => by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx; exact hL i) (by rw [monoWord_len']; exact hp m hm)
  choose! C hC using hb
  refine ⟨∑ m ∈ p.support, |p.coeff m| * max (C m) 0,
    Finset.sum_nonneg fun m _ => by positivity, fun T hT n => ?_⟩
  have hB : 0 ≤ ∏ q ∈ n.primeFactors, un T q := Finset.prod_nonneg fun q _ => WPB.WE.un_nonneg hT q
  unfold locCoef
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hC m hm T hT n).trans ?_) (abs_nonneg _)
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) hB

theorem prod_un_le_one {T : ℝ} (hT : 1 < T) {n : ℕ} (hn : (n : ℝ) ≤ T) :
    ∏ q ∈ n.primeFactors, un T q ≤ 1 := by
  refine Finset.prod_le_one₀ (fun q _ => WPB.WE.un_nonneg hT q) fun q hq => ?_
  have hq0 := Nat.pos_of_mem_primeFactors hq
  have hle : (q : ℝ) ≤ T := (Nat.cast_le.mpr (Nat.le_of_mem_primeFactors hq)).trans hn
  unfold un
  rw [div_le_one (Real.log_pos hT)]
  exact Real.log_le_log (by exact_mod_cast hq0) hle

end WPA

namespace WPA

theorem lpEval_eq_star_poly {ψ T U : ℝ} (hψ : 0 < ψ) (hT : 1 < T) (hU : 1 < U) (p : MvPolynomial (Fin nL) ℝ)
    (hp : lpLenLE L p 1) {z : ℂ} (hz : z.re = 1 / 2) :
    lpEval L ψ T z p = star (FejerPrimeMoments.polynomial (Finset.Icc 1 ⌊T ^ ψ⌋₊)
      (fun n => locCoef L ψ T p n / Real.sqrt n) U 1 z) := by
  have hLU := Real.log_pos hU
  rw [lpEval_eq_dsum L hψ hT p hp, FejerPrimeMoments.polynomial, star_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
  rw [FejerMultiplicity.on_line_power hz hn0, TMA.phase, TMA.lamOf]
  have e : (1 * Real.log U * z.im * (Real.log n / (1 * Real.log U)) : ℝ) = z.im * Real.log n := by
    field_simp
  rw [e]
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I]
  push_cast
  ring_nf

theorem poly_conj (S : Finset ℕ) (a : ℕ → ℝ) (U : ℝ) (z : ℂ) :
    FejerPrimeMoments.polynomial S a U 1 (star z) = star (FejerPrimeMoments.polynomial S a U 1 z) := by
  rw [FejerPrimeMoments.polynomial, FejerPrimeMoments.polynomial, star_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [TMA.phase, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
    Complex.conj_I, Complex.conj_im]
  congr 2
  push_cast
  ring

theorem conj_mem {z : ℂ} (hz : z ∈ Zeta23.zetaZeroConfig.carrier) :
    star z ∈ Zeta23.zetaZeroConfig.carrier ∧ Zeta23.zeroMult (star z) = Zeta23.zeroMult z := by
  have hz' : Zeta23.IsNontrivialZero z := hz
  obtain ⟨h0, h1, h2⟩ := hz'
  have hne : z ≠ 1 := fun h => by rw [h] at h2; simp at h2
  refine ⟨⟨?_, by simpa using h1, by simpa using h2⟩, ?_⟩
  · rw [Complex.star_def, Zeta23.riemannZeta_conj hne, h0, map_zero]
  · unfold Zeta23.zeroMult
    rw [Complex.star_def, Zeta23.analyticOrderAt_zeta_conj hne]

theorem div_sum_le (S : Finset ℕ) (K : ℕ) (a B : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C) (hB0 : ∀ n, 0 ≤ B n)
    (hS : ∀ n ∈ S, 1 ≤ n) (hB1 : ∀ n ∈ S, B n ≤ 1) (ha : ∀ n ∈ S, |a n| ≤ C * B n / Real.sqrt n) :
    ∑ n ∈ S, ∑ m ∈ S, |a n| * |a m| * FejerPrimeMoments.divisorMass K n m ≤
      2 * C ^ 2 * (∑ m ∈ S, B m / m) *
        ∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k / k := by
  classical

  have hone : ∀ k ∈ Finset.Icc 2 K, ∀ n m : ℕ, n ∈ S → m ∈ S → n = m * k →
      |a n| * |a m| * TMA.lamCoeff k ≤ C ^ 2 * (B m / m) * (ArithmeticFunction.vonMangoldt k / k) := by
    intro k hk n m hn hm hnm
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hm1 := hS m hm
    have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
    have han : |a n| ≤ C / (Real.sqrt m * Real.sqrt k) := by
      refine (ha n hn).trans ?_
      rw [hnm, Nat.cast_mul, Real.sqrt_mul hmR.le]
      gcongr
      calc C * B (m * k) ≤ C * 1 := mul_le_mul_of_nonneg_left (hB1 _ (hnm ▸ hn)) hC
        _ = C := mul_one C
    have ham := ha m hm
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt k := ArithmeticFunction.vonMangoldt_nonneg
    have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hkR
    have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmR
    unfold TMA.lamCoeff
    calc |a n| * |a m| * (ArithmeticFunction.vonMangoldt k / Real.sqrt k)
        ≤ (C / (Real.sqrt m * Real.sqrt k)) * (C * B m / Real.sqrt m) *
            (ArithmeticFunction.vonMangoldt k / Real.sqrt k) := by
          gcongr
      _ = C ^ 2 * (B m / (Real.sqrt m * Real.sqrt m)) *
            (ArithmeticFunction.vonMangoldt k / (Real.sqrt k * Real.sqrt k)) := by
          field_simp
      _ = _ := by rw [Real.mul_self_sqrt hmR.le, Real.mul_self_sqrt hkR.le]
  have hterm : ∀ k ∈ Finset.Icc 2 K, ∑ n ∈ S, ∑ m ∈ S, |a n| * |a m| *
      (TMA.lamCoeff k * ((if n = m * k then (1 : ℝ) else 0) + (if m = n * k then 1 else 0))) ≤
        2 * C ^ 2 * (∑ m ∈ S, B m / m) * (ArithmeticFunction.vonMangoldt k / k) := by
    intro k hk
    have h1 : ∑ n ∈ S, ∑ m ∈ S, |a n| * |a m| * (TMA.lamCoeff k * (if n = m * k then (1 : ℝ) else 0)) ≤
        C ^ 2 * (∑ m ∈ S, B m / m) * (ArithmeticFunction.vonMangoldt k / k) := by
      rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun m hm => ?_
      simp only [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq' S (m * k)]
      split_ifs with hmk
      · exact hone k hk _ m hmk hm rfl
      · have : 0 ≤ B m / m := div_nonneg (hB0 m) (Nat.cast_nonneg m)
        have : 0 ≤ ArithmeticFunction.vonMangoldt k / k :=
          div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg k)
        positivity
    have h2 : ∑ n ∈ S, ∑ m ∈ S, |a n| * |a m| * (TMA.lamCoeff k * (if m = n * k then (1 : ℝ) else 0)) ≤
        C ^ 2 * (∑ m ∈ S, B m / m) * (ArithmeticFunction.vonMangoldt k / k) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun n hn => ?_
      simp only [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq' S (n * k)]
      split_ifs with hnk
      · rw [mul_comm |a n|]; exact hone k hk _ n hnk hn rfl
      · have : 0 ≤ B n / n := div_nonneg (hB0 n) (Nat.cast_nonneg n)
        have : 0 ≤ ArithmeticFunction.vonMangoldt k / k :=
          div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg k)
        positivity
    have e : ∀ n m, |a n| * |a m| * (TMA.lamCoeff k * ((if n = m * k then (1 : ℝ) else 0) +
        (if m = n * k then 1 else 0))) = |a n| * |a m| * (TMA.lamCoeff k * (if n = m * k then (1 : ℝ) else 0)) +
        |a n| * |a m| * (TMA.lamCoeff k * (if m = n * k then (1 : ℝ) else 0)) := fun n m => by ring
    simp only [e, Finset.sum_add_distrib]
    linarith
  rw [Finset.mul_sum (Finset.Icc 2 K)]
  unfold FejerPrimeMoments.divisorMass
  simp only [Finset.mul_sum (s := Finset.Icc 2 K)]
  calc ∑ x ∈ S, ∑ y ∈ S, ∑ i ∈ Finset.Icc 2 K, |a x| * |a y| *
        (TMA.lamCoeff i * ((if x = y * i then (1 : ℝ) else 0) + (if y = x * i then 1 else 0)))
      = ∑ i ∈ Finset.Icc 2 K, ∑ x ∈ S, ∑ y ∈ S, |a x| * |a y| *
        (TMA.lamCoeff i * ((if x = y * i then (1 : ℝ) else 0) + (if y = x * i then 1 else 0))) :=
        (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum hterm

end WPA

theorem loc_mean_square (hRH : RiemannHypothesis) (w : TMA.HeightWeight) {nL : ℕ} (L : Fin nL → Letter)
    (hL : ∀ i, (L i).Regular) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1) (p : MvPolynomial (Fin nL) ℝ)
    (hp : lpLenLE L p 1) :
    ∃ C T₀ : ℝ, 0 ≤ C ∧ ∀ T ≥ T₀, ∀ U ≥ T, ∀ S : Finset Zeta23.zetaZeroConfig.carrier,
      (∀ z ∈ S, U ≤ |(z : ℂ).im| ∧ |(z : ℂ).im| ≤ 2 * U) →
        ∑ z ∈ S, (Zeta23.zeroMult (z : ℂ) : ℝ) * ‖lpEval L ψ T (z : ℂ) p‖ ^ 2 ≤ C * U * Real.log U := by
  classical
  obtain ⟨Cc, hCc, hcb⟩ := WPA.locCoef_bound L hL hψ hψ1.le p hp
  obtain ⟨Bf, hBf⟩ := WPB.flat_sum
  obtain ⟨D, hD, hev⟩ := PairMoments.hermitian_two hRH w hψ hψ1
  obtain ⟨U₁, hU₁⟩ := Filter.eventually_atTop.mp hev
  set κ := |w.kap1| / (2 * π) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set Q := Cc ^ 2 * max Bf 0 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set C₀ := Q * (19 * κ + 2 * D)
  have hC₀ : 0 ≤ C₀ := by positivity
  refine ⟨2 * C₀, max U₁ 3, by positivity, fun T hT U hU S hS => ?_⟩
  have hT3 : 3 ≤ T := le_trans (le_max_right _ _) hT
  have hT1 : 1 < T := by linarith
  have hT0 : 0 < T := by linarith
  have hU3 : 3 ≤ U := by linarith
  have hU1 : 1 < U := by linarith
  have hU0 : 0 < U := by linarith
  have hUU₁ : U₁ ≤ U := le_trans (le_max_left _ _) (le_trans hT hU)
  have hlogU : 1 ≤ Real.log U := by
    rw [Real.le_log_iff_exp_le hU0]; have := Real.exp_one_lt_d9; linarith
  set N := ⌊T ^ ψ⌋₊
  set SN := Finset.Icc 1 N
  set c : ℕ → ℝ := fun n => WPA.locCoef L ψ T p n
  set a : ℕ → ℝ := fun n => c n / Real.sqrt n
  set Bn : ℕ → ℝ := fun n => ∏ q ∈ n.primeFactors, un T q
  have hBn0 : ∀ n, 0 ≤ Bn n := fun n => Finset.prod_nonneg fun q _ => WPB.WE.un_nonneg hT1 q
  have hNT : (N : ℝ) ≤ T := (Nat.floor_le (by positivity)).trans (by
    calc T ^ ψ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1.le hψ1.le
      _ = T := Real.rpow_one T)
  have hSN : ∀ n ∈ SN, 1 ≤ n ∧ (n : ℝ) ≤ T := fun n hn => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
    exact ⟨h1, (Nat.cast_le.mpr h2).trans hNT⟩
  have hBn1 : ∀ n ∈ SN, Bn n ≤ 1 := fun n hn => WPA.prod_un_le_one hT1 (hSN n hn).2
  have ha : ∀ n ∈ SN, |a n| ≤ Cc * Bn n / Real.sqrt n := fun n hn => by
    simp only [a, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (hcb T hT1 n) (Real.sqrt_nonneg _)

  have hsq : ∑ n ∈ SN, a n ^ 2 ≤ Q := by
    have hpt : ∀ n ∈ SN, a n ^ 2 ≤ Cc ^ 2 * (Bn n / n) := fun n hn => by
      have h1 := ha n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (hSN n hn).1
      have hs : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by linarith)
      have hB := hBn1 n hn
      have hB0 := hBn0 n
      calc a n ^ 2 = |a n| ^ 2 := (sq_abs _).symm
        _ ≤ (Cc * Bn n / Real.sqrt n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = Cc ^ 2 * (Bn n ^ 2 / n) := by rw [div_pow, hs]; ring
        _ ≤ Cc ^ 2 * (Bn n / n) := by
            gcongr
            nlinarith
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((hBf T (by linarith) N hNT).trans (le_max_left _ _)) (by positivity)

  set K := TMA.Nmax U 1
  have hK1 : 1 ≤ K := by
    simp only [K, TMA.Nmax, Real.rpow_one]
    exact Nat.le_floor (by push_cast; linarith)
  have hKU : (K : ℝ) ≤ 2 * U := by
    simp only [K, TMA.Nmax, Real.rpow_one]; exact Nat.floor_le (by linarith)
  have hmert : ∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k / k ≤ Real.log U + 7 := by
    have h1 : ∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k / k ≤
        ∑ k ∈ Finset.Ioc 0 K, ArithmeticFunction.vonMangoldt k / k :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by
        rw [Finset.mem_Icc] at hk; rw [Finset.mem_Ioc]; omega)
        fun k _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg k)
    have h2 := Zeta23.Cheb.mertensFirst (x := (K : ℝ)) (by exact_mod_cast hK1)
    rw [Nat.floor_natCast] at h2
    have h3 : Real.log K ≤ Real.log 2 + Real.log U := by
      rw [← Real.log_mul (by norm_num) hU0.ne']
      exact Real.log_le_log (by exact_mod_cast hK1) hKU
    have h4 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have h5 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; linarith
    linarith [(abs_le.mp h2).2]
  have hdiv : ∑ n ∈ SN, ∑ m ∈ SN, |a n| * |a m| * FejerPrimeMoments.divisorMass K n m ≤
      2 * Q * (Real.log U + 7) := by
    have h := WPA.div_sum_le SN K a Bn hCc hBn0 (fun n hn => (hSN n hn).1) hBn1 ha
    have hfl : ∑ m ∈ SN, Bn m / m ≤ max Bf 0 := (hBf T (by linarith) N hNT).trans (le_max_left _ _)
    have hm0 : 0 ≤ ∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k / k :=
      Finset.sum_nonneg fun k _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg k)
    refine h.trans ?_
    calc 2 * Cc ^ 2 * (∑ m ∈ SN, Bn m / m) * ∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k / k
        ≤ 2 * Cc ^ 2 * max Bf 0 * (Real.log U + 7) := by gcongr
      _ = 2 * Q * (Real.log U + 7) := by simp only [hQ]; ring

  have hpos : ∀ S' : Finset Zeta23.zetaZeroConfig.carrier, (∀ z ∈ S', U ≤ (z : ℂ).im ∧ (z : ℂ).im ≤ 2 * U) →
      ∑ z ∈ S', (Zeta23.zeroMult (z : ℂ) : ℝ) * ‖lpEval L ψ T (z : ℂ) p‖ ^ 2 ≤ C₀ * U * Real.log U := by
    intro S' hS'
    have hKr : SN ⊆ BHB.Krange ψ U :=
      Finset.Icc_subset_Icc_right (Nat.floor_mono (Real.rpow_le_rpow hT0.le hU hψ.le))
    obtain ⟨v, hv, hvb⟩ := hU₁ U hUU₁ SN SN hKr hKr a a
    have hx : ∀ z : Zeta23.zetaZeroConfig.carrier,
        ‖lpEval L ψ T (z : ℂ) p‖ = ‖FejerPrimeMoments.polynomial SN a U 1 z‖ := fun z => by
      rw [WPA.lpEval_eq_star_poly hψ hT1 hU1 p hp (Zeta23.RH_implies_on_line hRH z.2), norm_star]
    have hPP : ∀ z : ℂ, (FejerPrimeMoments.polynomial SN a U 1 z *
        (starRingEnd ℂ) (FejerPrimeMoments.polynomial SN a U 1 z)).re =
          ‖FejerPrimeMoments.polynomial SN a U 1 z‖ ^ 2 := fun z => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hcw0 : ∀ z : Zeta23.zetaZeroConfig.carrier, 0 ≤ TMA.cw w.h U z := fun z =>
      mul_nonneg (Nat.cast_nonneg _) (w.h_nonneg _)
    have h1 : ∑ z ∈ S', (Zeta23.zeroMult (z : ℂ) : ℝ) * ‖lpEval L ψ T (z : ℂ) p‖ ^ 2 ≤
        ∑ z ∈ S', TMA.cw w.h U z * (FejerPrimeMoments.polynomial SN a U 1 z *
          (starRingEnd ℂ) (FejerPrimeMoments.polynomial SN a U 1 z)).re := by
      refine Finset.sum_le_sum fun z hz => ?_
      rw [hx, hPP]
      have hh : 1 ≤ w.h ((z : ℂ).im / U) := w.h_ge_one _
        (by rw [le_div_iff₀ hU0]; linarith [(hS' z hz).1]) (by rw [div_le_iff₀ hU0]; linarith [(hS' z hz).2])
      unfold TMA.cw
      have hm : (0 : ℝ) ≤ Zeta23.zeroMult (z : ℂ) := Nat.cast_nonneg _
      have := sq_nonneg ‖FejerPrimeMoments.polynomial SN a U 1 z‖
      nlinarith [mul_le_mul_of_nonneg_left hh hm]
    have h2 : ∑ z ∈ S', TMA.cw w.h U z * (FejerPrimeMoments.polynomial SN a U 1 z *
        (starRingEnd ℂ) (FejerPrimeMoments.polynomial SN a U 1 z)).re ≤ v :=
      sum_le_hasSum S' (fun z _ => by rw [hPP]; exact mul_nonneg (hcw0 z) (sq_nonneg _)) hv

    have hlog2π : |Real.log (U / (2 * π))| ≤ Real.log U + 2 := by
      have h2π : 0 < 2 * π := by positivity
      rw [Real.log_div hU0.ne' h2π.ne']
      have a1 : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
      have a2 : Real.log (2 * π) ≤ 2 := by
        rw [Real.log_le_iff_le_exp h2π]
        have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have := Real.exp_one_gt_d9
        rw [he]; nlinarith [Real.pi_lt_d2]
      rw [abs_le]; constructor <;> linarith
    have hk : ∀ n m, |PairMoments.kzero w U n m| ≤
        (if n = m then U * κ * |Real.log (U / (2 * π))| else 0) +
          U * κ * FejerPrimeMoments.divisorMass K n m := by
      intro n m
      unfold PairMoments.kzero
      refine (abs_sub _ _).trans (add_le_add ?_ (le_of_eq ?_))
      · split_ifs
        · rw [abs_mul, abs_mul, abs_div, abs_of_pos hU0, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
        · simp
      · rw [abs_mul, abs_mul, abs_div, abs_of_pos hU0, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
          abs_of_nonneg (FejerPrimeMoments.divisorMass_nonneg _ _ _)]
    have hX : ∑ n ∈ SN, ∑ m ∈ SN, a n * a m * PairMoments.kzero w U n m ≤
        U * κ * |Real.log (U / (2 * π))| * ∑ n ∈ SN, a n ^ 2 +
          U * κ * ∑ n ∈ SN, ∑ m ∈ SN, |a n| * |a m| * FejerPrimeMoments.divisorMass K n m := by
      calc ∑ n ∈ SN, ∑ m ∈ SN, a n * a m * PairMoments.kzero w U n m
          ≤ ∑ n ∈ SN, ∑ m ∈ SN, |a n| * |a m| * ((if n = m then U * κ * |Real.log (U / (2 * π))| else 0) +
              U * κ * FejerPrimeMoments.divisorMass K n m) := by
            refine Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun m _ => ?_
            refine (le_abs_self _).trans ?_
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_left (hk n m) (by positivity)
        _ = U * κ * |Real.log (U / (2 * π))| * ∑ n ∈ SN, a n ^ 2 +
              U * κ * ∑ n ∈ SN, ∑ m ∈ SN, |a n| * |a m| * FejerPrimeMoments.divisorMass K n m := by
            simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
            congr 1
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun n hn => ?_
              rw [Finset.sum_ite_eq SN n (fun m => |a n| * |a m| * (U * κ * |Real.log (U / (2 * π))|)),
                if_pos hn, ← sq_abs (a n)]
              ring
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun m _ => by ring
    have hv' : v ≤ C₀ * U * Real.log U := by
      have hvb' := (abs_le.mp hvb).2
      have hsum2 : ∑ n ∈ SN, a n ^ 2 + ∑ m ∈ SN, a m ^ 2 ≤ 2 * Q := by linarith
      have e1 : U * κ * |Real.log (U / (2 * π))| * ∑ n ∈ SN, a n ^ 2 ≤ U * κ * (3 * Real.log U) * Q := by
        have : |Real.log (U / (2 * π))| ≤ 3 * Real.log U := by linarith
        have hs0 : 0 ≤ ∑ n ∈ SN, a n ^ 2 := Finset.sum_nonneg fun n _ => sq_nonneg _
        gcongr
      have e2 : U * κ * ∑ n ∈ SN, ∑ m ∈ SN, |a n| * |a m| * FejerPrimeMoments.divisorMass K n m ≤
          U * κ * (16 * Q * Real.log U) := by
        refine mul_le_mul_of_nonneg_left (hdiv.trans ?_) (by positivity)
        nlinarith
      have e3 : D * U * (∑ n ∈ SN, a n ^ 2 + ∑ m ∈ SN, a m ^ 2) ≤ 2 * D * Q * U * Real.log U := by
        have := mul_le_mul_of_nonneg_left hsum2 (by positivity : 0 ≤ D * U)
        have : D * U * (2 * Q) ≤ D * U * (2 * Q) * Real.log U := le_mul_of_one_le_right (by positivity) hlogU
        nlinarith
      have e4 : C₀ * U * Real.log U =
          U * κ * (3 * Real.log U) * Q + U * κ * (16 * Q * Real.log U) + 2 * D * Q * U * Real.log U := by
        simp only [C₀]
        ring
      linarith
    linarith

  rw [← Finset.sum_filter_add_sum_filter_not S (fun z : Zeta23.zetaZeroConfig.carrier => 0 < (z : ℂ).im)]
  have hP : ∑ z ∈ S.filter (fun z : Zeta23.zetaZeroConfig.carrier => 0 < (z : ℂ).im),
      (Zeta23.zeroMult (z : ℂ) : ℝ) * ‖lpEval L ψ T (z : ℂ) p‖ ^ 2 ≤ C₀ * U * Real.log U :=
    hpos _ fun z hz => by
      obtain ⟨hzS, hz0⟩ := Finset.mem_filter.mp hz
      have h := hS z hzS
      rw [abs_of_pos hz0] at h
      exact h
  set cc : Zeta23.zetaZeroConfig.carrier → Zeta23.zetaZeroConfig.carrier :=
    fun z => ⟨star (z : ℂ), (WPA.conj_mem z.2).1⟩
  have hcc_inj : Set.InjOn cc (S.filter (fun z : Zeta23.zetaZeroConfig.carrier => ¬ 0 < (z : ℂ).im) : Set _) :=
    fun z _ z' _ h => by
      have : star (z : ℂ) = star (z' : ℂ) := congrArg Subtype.val h
      exact Subtype.ext (star_injective this)
  have hN : ∑ z ∈ S.filter (fun z : Zeta23.zetaZeroConfig.carrier => ¬ 0 < (z : ℂ).im),
      (Zeta23.zeroMult (z : ℂ) : ℝ) * ‖lpEval L ψ T (z : ℂ) p‖ ^ 2 ≤ C₀ * U * Real.log U := by
    have hfun : ∀ z : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult (z : ℂ) : ℝ) * ‖lpEval L ψ T (z : ℂ) p‖ ^ 2 =
          (Zeta23.zeroMult ((cc z : ℂ)) : ℝ) * ‖lpEval L ψ T ((cc z : ℂ)) p‖ ^ 2 := fun z => by
      have hre : (z : ℂ).re = 1 / 2 := Zeta23.RH_implies_on_line hRH z.2
      have hre' : (star (z : ℂ)).re = 1 / 2 := by simpa using hre
      simp only [cc]
      rw [(WPA.conj_mem z.2).2, WPA.lpEval_eq_star_poly hψ hT1 hU1 p hp hre',
        WPA.lpEval_eq_star_poly hψ hT1 hU1 p hp hre, WPA.poly_conj, norm_star, norm_star, norm_star]
    rw [Finset.sum_congr rfl fun z _ => hfun z, ← Finset.sum_image (f := fun z : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult (z : ℂ) : ℝ) * ‖lpEval L ψ T (z : ℂ) p‖ ^ 2) hcc_inj]
    refine hpos _ fun z hz => ?_
    obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hzS, hz0⟩ := Finset.mem_filter.mp hz₀
    have h := hS z₀ hzS
    have hneg : (z₀ : ℂ).im < 0 := by
      rcases lt_or_eq_of_le (not_lt.mp hz0) with h' | h'
      · exact h'
      · rw [h', abs_zero] at h; linarith [h.1]
    rw [abs_of_neg hneg] at h
    simp only [cc, Complex.star_def, Complex.conj_im]
    exact ⟨h.1, h.2⟩
  linarith
end Distinct67
end
end Src_Distinct67_WPA_Localiser

section Src_Distinct67_WPA_LocSmooth

open MeasureTheory Filter Complex Matrix
open scoped BigOperators Real ComplexOrder

noncomputable section

namespace Distinct67

namespace WPA

variable {ν : ℕ}

theorem norm_cpow_neg_half {n : ℕ} (hn : 0 < n) {s : ℂ} (hs : s.re = 1 / 2) :
    ‖(n : ℂ) ^ (-s)‖ = 1 / Real.sqrt n := by
  rw [Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re, hs, Real.sqrt_eq_rpow,
    Real.rpow_neg (Nat.cast_nonneg _), one_div, one_div]

theorem norm_Jwin_le (W : Fin ν → Window) {ψ T : ℝ} (hψ : 0 < ψ) (hT : 1 < T) (j k : Fin ν) {s : ℂ}
    (hs : s.re = 1 / 2) :
    ‖Jwin W ψ T j k s‖ ≤ 2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm / Real.log T *
      ((2 * Real.log 4 + 16) * Real.sqrt (T ^ ψ)) := by
  have hL := Real.log_pos hT
  set Φ := 2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm
  unfold Jwin
  refine (norm_sum_le _ _).trans ?_
  have hpt : ∀ n ∈ Finset.Icc 1 ⌊T ^ ψ⌋₊, ‖((ArithmeticFunction.vonMangoldt n / Real.log T : ℝ) : ℂ) *
      phiW W ψ j k (un T n) * (n : ℂ) ^ (-s)‖ ≤ Φ / Real.log T * (ArithmeticFunction.vonMangoldt n / Real.sqrt n) := by
    intro n hn
    have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
    rw [norm_mul, norm_mul, norm_cpow_neg_half hn0 hs, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hL.le)]
    have := phiW_norm_le W hψ j k (un T n)
    have hΛ := (ArithmeticFunction.vonMangoldt_nonneg (n := n))
    calc ArithmeticFunction.vonMangoldt n / Real.log T * ‖phiW W ψ j k (un T n)‖ * (1 / Real.sqrt n)
        ≤ ArithmeticFunction.vonMangoldt n / Real.log T * Φ * (1 / Real.sqrt n) := by gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum]
  have hset : Finset.Icc 1 ⌊T ^ ψ⌋₊ = Finset.Ioc 0 ⌊T ^ ψ⌋₊ := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hset]
  have hx : 1 ≤ T ^ ψ := Real.one_le_rpow hT.le hψ.le
  have hΦ : 0 ≤ Φ / Real.log T := by
    have := (W j).bvNorm_nonneg; have := (W k).bvNorm_nonneg
    have : 0 < ψ⁻¹ := inv_pos.mpr hψ
    positivity
  exact mul_le_mul_of_nonneg_left (Zeta23.Cheb.sum_vonMangoldt_div_sqrt_le hx) hΦ

theorem abs_locForm_le (W : Fin ν → Window) (ψ T : ℝ) (μ : ℕ) {ι : Type*} [Fintype ι]
    (H : Matrix (Fin ν × ι) (Fin ν × ι) ℝ) (xv : ι → ℂ) (s : ℂ) {Mb : ℝ}
    (hMb : ∀ j k, ‖(Mo W ψ T s - (μ : ℂ) • ccStar W) j k‖ ≤ Mb) :
    |locForm W ψ T μ H xv s| ≤ (∑ p, ∑ q, |H p q|) * Mb * ∑ i, ‖xv i‖ ^ 2 := by
  set X := ∑ i, ‖xv i‖ ^ 2
  have hX : ∀ i, ‖xv i‖ ^ 2 ≤ X := fun i =>
    Finset.single_le_sum (f := fun i => ‖xv i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ i)
  unfold locForm
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun q _ => ?_
  have hM := hMb p.1 q.1
  have hM0 : 0 ≤ Mb := (norm_nonneg _).trans hM
  have hxx : ‖xv p.2‖ * ‖xv q.2‖ ≤ X := by
    have h1 := hX p.2; have h2 := hX q.2
    nlinarith [sq_nonneg (‖xv p.2‖ - ‖xv q.2‖), norm_nonneg (xv p.2), norm_nonneg (xv q.2)]
  rw [abs_mul]
  calc |H p q| * |((Mo W ψ T s - (μ : ℂ) • ccStar W) p.1 q.1 * xv p.2 * star (xv q.2)).re|
      ≤ |H p q| * (Mb * X) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (H p q))
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, norm_mul, norm_star, mul_assoc]
        exact mul_le_mul hM hxx (by positivity) hM0
    _ = |H p q| * Mb * X := by ring

theorem norm_Mo_sub_le (W : Fin ν → Window) {ψ T : ℝ} (hψ : 0 < ψ) (hT : 1 < T) (μ : ℕ) {s : ℂ}
    (hs : s.re = 1 / 2) (j k : Fin ν) :
    ‖(Mo W ψ T s - (μ : ℂ) • ccStar W) j k‖ ≤
      2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm * (1 + 2 / Real.log T * ((2 * Real.log 4 + 16) *
        Real.sqrt (T ^ ψ))) + μ * (W j).bvNorm * (W k).bvNorm := by
  have hG : ‖Gmat W ψ j k‖ ≤ 2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm := phiW_norm_le W hψ j k 0
  have hJ1 := norm_Jwin_le W hψ hT j k hs
  have hJ2 := norm_Jwin_le W hψ hT k j hs
  have hc : ∀ i, ‖cvec W i‖ ≤ (W i).bvNorm := fun i =>
    (norm_integral_le_integral_norm _).trans (W i).l1_le_bvNorm
  simp only [Mo, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ccStar,
    Matrix.vecMulVec_apply, Pi.star_apply]
  have e1 : ∀ a b c d : ℂ, ‖a - b - c - d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := fun a b c d => by
    calc ‖a - b - c - d‖ ≤ ‖a - b - c‖ + ‖d‖ := norm_sub_le _ _
      _ ≤ ‖a - b‖ + ‖c‖ + ‖d‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by gcongr; exact norm_sub_le _ _
  refine (e1 _ _ _ _).trans ?_
  rw [norm_star, norm_mul, norm_mul, norm_star, Complex.norm_natCast]
  have h4 : (μ : ℝ) * (‖cvec W j‖ * ‖cvec W k‖) ≤ μ * ((W j).bvNorm * (W k).bvNorm) := by
    have := hc j; have := hc k
    have := norm_nonneg (cvec W j); have := norm_nonneg (cvec W k)
    have := (W j).bvNorm_nonneg
    gcongr
  have e2 : 2 * π * ψ⁻¹ * (W k).bvNorm * (W j).bvNorm = 2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm := by ring
  rw [e2] at hJ2
  have e3 : 2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm * (1 + 2 / Real.log T * ((2 * Real.log 4 + 16) *
        Real.sqrt (T ^ ψ))) + μ * (W j).bvNorm * (W k).bvNorm =
      2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm +
        2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm / Real.log T * ((2 * Real.log 4 + 16) * Real.sqrt (T ^ ψ)) +
        2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm / Real.log T * ((2 * Real.log 4 + 16) * Real.sqrt (T ^ ψ)) +
        μ * ((W j).bvNorm * (W k).bvNorm) := by ring
  rw [e3]
  linarith

theorem errProf_nonneg {K ψ T γ : ℝ} (hK : 0 ≤ K) (hψ : 0 < ψ) (hT : 1 < T) (hγ : 2 ≤ |γ|) :
    0 ≤ errProf K ψ T γ := by
  have hL := Real.log_pos hT
  have hγ0 : 0 < |γ| := by linarith
  have h1 : 0 ≤ Real.log (1 + |γ|) := Real.log_nonneg (by linarith)
  have h2 : 0 ≤ Real.log (1 + ψ * Real.log T / (2 * π)) := Real.log_nonneg (by
    have : 0 ≤ ψ * Real.log T / (2 * π) := by positivity
    linarith)
  unfold errProf
  positivity

theorem pointwise_lower (W : Fin ν → Window) {ψ T K : ℝ} (hψ : 0 < ψ) (hT : 1 < T) (hK : 0 ≤ K)
    (μ : ℕ) (χ : ℕ → ℝ) (hχ : ∀ m, 0 ≤ χ m ∧ χ m ≤ 1) (hχμ : ∀ m, m < μ → χ m = 0)
    {ι : Type*} [Fintype ι] (H : Matrix (Fin ν × ι) (Fin ν × ι) ℝ) (hH : H.PosSemidef) (xv : ι → ℂ)
    (ρ : Zeta23.zetaZeroConfig.carrier) (hγ : 2 ≤ |(ρ : ℂ).im|)
    (hE : ∀ j k, ‖Emat W ψ T (lambdaGamma T (ρ : ℂ).im) ρ j k‖ ≤
      (π * (W j).bvNorm) * (π * (W k).bvNorm) * errProf K ψ T (ρ : ℂ).im) :
    -(H.trace * (∑ i, ‖xv i‖ ^ 2) * ((∑ j, ∑ k, ‖Gmat W ψ j k‖) * max (lambdaGamma T (ρ : ℂ).im - 1) 0 +
        (∑ j, ∑ k, (π * (W j).bvNorm) * (π * (W k).bvNorm)) * errProf K ψ T (ρ : ℂ).im)) ≤
      χ (Zeta23.zeroMult ρ) * locForm W ψ T μ H xv ρ := by
  classical
  set cG := ∑ j, ∑ k, ‖Gmat W ψ j k‖
  set A := ∑ j, ∑ k, (π * (W j).bvNorm) * (π * (W k).bvNorm)
  set e := errProf K ψ T (ρ : ℂ).im
  have he : 0 ≤ e := errProf_nonneg hK hψ hT hγ
  have hcG : 0 ≤ cG := by positivity
  have hA : 0 ≤ A := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => by
    have := (W j).bvNorm_nonneg; have := (W k).bvNorm_nonneg; positivity
  set δ := cG * max (lambdaGamma T (ρ : ℂ).im - 1) 0 + A * e
  have hδ : 0 ≤ δ := by positivity
  have htr : 0 ≤ H.trace := hH.trace_nonneg
  have hX : 0 ≤ ∑ i, ‖xv i‖ ^ 2 := by positivity
  have hRHS : -(H.trace * (∑ i, ‖xv i‖ ^ 2) * δ) ≤ 0 := by
    have := mul_nonneg (mul_nonneg htr hX) hδ; linarith
  obtain ⟨hχ0, hχ1⟩ := hχ (Zeta23.zeroMult ρ)
  by_cases hμ : μ ≤ Zeta23.zeroMult ρ
  · have hpsd := Mo_psd_of W hψ hT ρ hμ (lambdaGamma T (ρ : ℂ).im) δ (by
      have : ∑ j, ∑ k, ‖Emat W ψ T (lambdaGamma T (ρ : ℂ).im) ρ j k‖ ≤ A * e := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ => by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k _ => hE j k
      have : max (lambdaGamma T (ρ : ℂ).im - 1) 0 * cG = cG * max (lambdaGamma T (ρ : ℂ).im - 1) 0 := mul_comm _ _
      linarith)
    have hlf := loc_trace_bound_gen (Mo W ψ T ρ - (μ : ℂ) • ccStar W) hδ hpsd H hH xv
    change -(δ * H.trace * ∑ i, ‖xv i‖ ^ 2) ≤ locForm W ψ T μ H xv ρ at hlf
    have hlf' : -(H.trace * (∑ i, ‖xv i‖ ^ 2) * δ) ≤ locForm W ψ T μ H xv ρ := by linarith
    rcases le_total 0 (locForm W ψ T μ H xv ρ) with h | h
    · exact hRHS.trans (mul_nonneg hχ0 h)
    · calc -(H.trace * (∑ i, ‖xv i‖ ^ 2) * δ) ≤ locForm W ψ T μ H xv ρ := hlf'
        _ ≤ χ (Zeta23.zeroMult ρ) * locForm W ψ T μ H xv ρ := by nlinarith
  · rw [hχμ _ (not_le.mp hμ), zero_mul]
    exact hRHS

theorem errProf_split {K ψ T γ δ : ℝ} (hK : 0 ≤ K) (hψ : 0 < ψ) (hT : 1 < T) (hγ : 2 ≤ |γ|) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    errProf K ψ T γ ≤ (2 * Real.exp (ψ * Real.log T / 2) * (2 * π / (ψ * Real.log T)) ^ 2 +
        K * (2 * π / (ψ * Real.log T))) / γ ^ 2 +
      K * (2 * π / (ψ * Real.log T)) ^ 2 * (1 + 2 / δ + Real.log (1 + ψ * Real.log T / (2 * π))) *
        |γ| ^ (δ - 1) := by
  have hL := Real.log_pos hT
  set ϱ := 2 * π / (ψ * Real.log T)
  have hϱ : 0 < ϱ := by positivity
  set ℓ := Real.log (1 + ψ * Real.log T / (2 * π))
  have hℓ0 : 0 ≤ ψ * Real.log T / (2 * π) := by positivity
  have hℓ : 0 ≤ ℓ := Real.log_nonneg (by linarith)
  have hγ0 : 0 < |γ| := by linarith
  have hγ2 : γ ^ 2 = |γ| ^ 2 := (sq_abs γ).symm
  unfold errProf
  rw [← sq_abs γ] at *

  have hp : Real.exp (ψ * Real.log T / 2) / max 1 (|γ| / ϱ) ^ 2 ≤ Real.exp (ψ * Real.log T / 2) * ϱ ^ 2 / |γ| ^ 2 := by
    have hm : (|γ| / ϱ) ^ 2 ≤ max 1 (|γ| / ϱ) ^ 2 := pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2
    calc Real.exp (ψ * Real.log T / 2) / max 1 (|γ| / ϱ) ^ 2 ≤ Real.exp (ψ * Real.log T / 2) / (|γ| / ϱ) ^ 2 :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hm
      _ = _ := by field_simp

  have hpow : |γ| ^ (δ - 1) = |γ| ^ δ / |γ| := by
    rw [Real.rpow_sub hγ0, Real.rpow_one]
  have hγδ : 1 ≤ |γ| ^ δ := Real.one_le_rpow (by linarith) hδ.le
  have hlog : Real.log (1 + |γ|) ≤ 2 / δ * |γ| ^ δ := by
    have h1 := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ 1 + |γ|) hδ
    have h2 : (1 + |γ|) ^ δ ≤ (2 * |γ|) ^ δ := Real.rpow_le_rpow (by linarith) (by linarith) hδ.le
    have h3 : (2 * |γ|) ^ δ = 2 ^ δ * |γ| ^ δ := Real.mul_rpow (by norm_num) hγ0.le
    have h4 : (2 : ℝ) ^ δ ≤ 2 := by
      calc (2 : ℝ) ^ δ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ1
        _ = 2 := Real.rpow_one 2
    have : (1 + |γ|) ^ δ / δ ≤ 2 * |γ| ^ δ / δ := by
      apply div_le_div_of_nonneg_right _ hδ.le
      rw [h3] at h2; nlinarith [Real.rpow_nonneg hγ0.le δ]
    calc Real.log (1 + |γ|) ≤ 2 * |γ| ^ δ / δ := h1.trans this
      _ = 2 / δ * |γ| ^ δ := by ring
  have hbr : 1 + Real.log (1 + |γ|) + ℓ ≤ (1 + 2 / δ + ℓ) * |γ| ^ δ := by nlinarith
  have hl : ϱ ^ 2 * (1 + Real.log (1 + |γ|) + ℓ) / |γ| ≤ ϱ ^ 2 * (1 + 2 / δ + ℓ) * |γ| ^ (δ - 1) := by
    rw [hpow, mul_div_assoc', div_le_div_iff_of_pos_right hγ0, mul_assoc]
    exact mul_le_mul_of_nonneg_left hbr (by positivity)
  have hK' := mul_le_mul_of_nonneg_left hl hK
  calc 2 * (Real.exp (ψ * Real.log T / 2) / max 1 (|γ| / ϱ) ^ 2) +
        K * (ϱ / |γ| ^ 2 + ϱ ^ 2 * (1 + Real.log (1 + |γ|) + ℓ) / |γ|)
      ≤ 2 * (Real.exp (ψ * Real.log T / 2) * ϱ ^ 2 / |γ| ^ 2) +
        K * (ϱ / |γ| ^ 2) + K * (ϱ ^ 2 * (1 + 2 / δ + ℓ) * |γ| ^ (δ - 1)) := by nlinarith
    _ = _ := by ring

theorem sum_errProf_le (w : TMA.HeightWeight) {B Nc Cw T δ E₁ E₂ : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x, |x| ≤ 1 → w.h x ≤ B * x ^ 2) (hT : 2 ≤ T) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hE₁ : 0 ≤ E₁)
    (hE₂ : 0 ≤ E₂)
    (hcount : ∀ s : Finset Zeta23.zetaZeroConfig.carrier, (∀ z ∈ s, |(z : ℂ).im| ≤ T) →
      ∑ z ∈ s, (Zeta23.zeroMult (z : ℂ) : ℝ) ≤ Nc)
    (hcw : ∀ s : Finset Zeta23.zetaZeroConfig.carrier, ∑ z ∈ s, TMA.cw w.h T z ≤ Cw)
    (s : Finset Zeta23.zetaZeroConfig.carrier) (hs : ∀ z ∈ s, 2 ≤ |(z : ℂ).im|) :
    ∑ z ∈ s, TMA.cw w.h T z * (E₁ / ((z : ℂ).im) ^ 2 + E₂ * |(z : ℂ).im| ^ (δ - 1)) ≤
      (E₁ / T ^ 2 + E₂ * T ^ (δ - 1)) * (B * Nc + Cw) := by
  classical
  have hT0 : 0 < T := by linarith
  set g : ℝ := E₁ / T ^ 2 + E₂ * T ^ (δ - 1)
  have hg : 0 ≤ g := by positivity
  rw [← Finset.sum_filter_add_sum_filter_not s (fun z : Zeta23.zetaZeroConfig.carrier => |(z : ℂ).im| ≤ T)]
  have hcw0 : ∀ z : Zeta23.zetaZeroConfig.carrier, 0 ≤ TMA.cw w.h T z := fun z =>
    mul_nonneg (Nat.cast_nonneg _) (w.h_nonneg _)

  have hlow : ∑ z ∈ s.filter (fun z : Zeta23.zetaZeroConfig.carrier => |(z : ℂ).im| ≤ T),
      TMA.cw w.h T z * (E₁ / ((z : ℂ).im) ^ 2 + E₂ * |(z : ℂ).im| ^ (δ - 1)) ≤ g * B * Nc := by
    have hpt : ∀ z ∈ s.filter (fun z : Zeta23.zetaZeroConfig.carrier => |(z : ℂ).im| ≤ T),
        TMA.cw w.h T z * (E₁ / ((z : ℂ).im) ^ 2 + E₂ * |(z : ℂ).im| ^ (δ - 1)) ≤
          g * B * (Zeta23.zeroMult (z : ℂ) : ℝ) := by
      intro z hz
      simp only [Finset.mem_filter] at hz
      obtain ⟨hzs, hzT⟩ := hz
      have hγ := hs z hzs
      have hγ0 : 0 < |(z : ℂ).im| := by linarith
      have hx : |(z : ℂ).im / T| ≤ 1 := by rw [abs_div, abs_of_pos hT0, div_le_one hT0]; exact hzT
      have hcwz : TMA.cw w.h T z ≤ (Zeta23.zeroMult (z : ℂ) : ℝ) * (B * ((z : ℂ).im / T) ^ 2) :=
        mul_le_mul_of_nonneg_left (hB _ hx) (Nat.cast_nonneg _)
      have hsq : ((z : ℂ).im) ^ 2 = |(z : ℂ).im| ^ 2 := (sq_abs _).symm
      have hm := (Nat.cast_nonneg (Zeta23.zeroMult (z : ℂ)) : (0 : ℝ) ≤ _)
      have hr : |(z : ℂ).im| ^ 2 * |(z : ℂ).im| ^ (δ - 1) ≤ T ^ 2 * T ^ (δ - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hγ0, ← Real.rpow_add hT0]
        exact Real.rpow_le_rpow (abs_nonneg _) hzT (by push_cast; linarith)
      calc TMA.cw w.h T z * (E₁ / ((z : ℂ).im) ^ 2 + E₂ * |(z : ℂ).im| ^ (δ - 1))
          ≤ (Zeta23.zeroMult (z : ℂ) : ℝ) * (B * ((z : ℂ).im / T) ^ 2) *
              (E₁ / ((z : ℂ).im) ^ 2 + E₂ * |(z : ℂ).im| ^ (δ - 1)) :=
            mul_le_mul_of_nonneg_right hcwz (by positivity)
        _ = (Zeta23.zeroMult (z : ℂ) : ℝ) * B * (E₁ / T ^ 2 +
              E₂ * (|(z : ℂ).im| ^ 2 * |(z : ℂ).im| ^ (δ - 1)) / T ^ 2) := by
            rw [div_pow, hsq]; field_simp
        _ ≤ (Zeta23.zeroMult (z : ℂ) : ℝ) * B * (E₁ / T ^ 2 + E₂ * (T ^ 2 * T ^ (δ - 1)) / T ^ 2) := by
            gcongr
        _ = g * B * (Zeta23.zeroMult (z : ℂ) : ℝ) := by simp only [g]; field_simp
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hcount _ fun z hz => (Finset.mem_filter.mp hz).2) (by positivity)

  have hhigh : ∑ z ∈ s.filter (fun z : Zeta23.zetaZeroConfig.carrier => ¬ |(z : ℂ).im| ≤ T),
      TMA.cw w.h T z * (E₁ / ((z : ℂ).im) ^ 2 + E₂ * |(z : ℂ).im| ^ (δ - 1)) ≤ g * Cw := by
    have hpt : ∀ z ∈ s.filter (fun z : Zeta23.zetaZeroConfig.carrier => ¬ |(z : ℂ).im| ≤ T),
        TMA.cw w.h T z * (E₁ / ((z : ℂ).im) ^ 2 + E₂ * |(z : ℂ).im| ^ (δ - 1)) ≤ g * TMA.cw w.h T z := by
      intro z hz
      simp only [Finset.mem_filter, not_le] at hz
      have hTz := hz.2
      have hγ0 : 0 < |(z : ℂ).im| := by linarith
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (hcw0 z)
      have h1 : E₁ / ((z : ℂ).im) ^ 2 ≤ E₁ / T ^ 2 := by
        rw [← sq_abs]
        exact div_le_div_of_nonneg_left hE₁ (by positivity) (pow_le_pow_left₀ hT0.le hTz.le 2)
      have h2 : |(z : ℂ).im| ^ (δ - 1) ≤ T ^ (δ - 1) :=
        Real.rpow_le_rpow_of_nonpos hT0 hTz.le (by linarith)
      have := mul_le_mul_of_nonneg_left h2 hE₂
      simp only [g]; linarith
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hcw _) hg
  calc _ ≤ g * B * Nc + g * Cw := add_le_add hlow hhigh
    _ = g * (B * Nc + Cw) := by ring

theorem eventually_small {a : ℝ} (ha : a < 1) (C : ℝ) (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, C * T ^ a * Real.log T ^ b ≤ ε * T := by
  have ho := (isLittleO_log_rpow_rpow_atTop (b : ℝ) (by linarith : 0 < 1 - a)).def
    (by positivity : 0 < ε / (|C| + 1))
  filter_upwards [ho, eventually_ge_atTop (1 : ℝ)] with T hT hT1
  have hT0 : 0 < T := by linarith
  have hlog : 0 ≤ Real.log T := Real.log_nonneg hT1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_natCast, abs_of_nonneg (pow_nonneg hlog b),
    abs_of_nonneg (Real.rpow_nonneg hT0.le _)] at hT
  have hTa : 0 < T ^ a := Real.rpow_pos_of_pos hT0 a
  have hprod : T ^ a * T ^ (1 - a) = T := by rw [← Real.rpow_add hT0]; simp
  calc C * T ^ a * Real.log T ^ b ≤ |C| * T ^ a * Real.log T ^ b := by
        gcongr; exact le_abs_self C
    _ ≤ |C| * T ^ a * (ε / (|C| + 1) * T ^ (1 - a)) := by gcongr
    _ = |C| / (|C| + 1) * ε * (T ^ a * T ^ (1 - a)) := by ring
    _ ≤ 1 * ε * T := by
        rw [hprod]
        gcongr
        rw [div_le_one (by positivity)]; linarith
    _ = ε * T := by ring

theorem crude_T {ψ T : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) (hT : 5 ≤ T) :
    1 ≤ Real.log T ∧ 2 * π / (ψ * Real.log T) ≤ 2 * π / ψ ∧ Real.exp (ψ * Real.log T / 2) ≤ T ^ (1 / 2 : ℝ) ∧
      Real.log (1 + ψ * Real.log T / (2 * π)) ≤ Real.log T ∧ (2 * T + 5) * Real.log (T + 5) ≤ 6 * T * Real.log T := by
  have hT0 : 0 < T := by linarith
  have hL1 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]; have := Real.exp_one_lt_d9; linarith
  have hL : 0 < Real.log T := by linarith
  refine ⟨hL1, ?_, ?_, ?_, ?_⟩
  · apply div_le_div_of_nonneg_left (by positivity) hψ
    nlinarith
  · rw [Real.rpow_def_of_pos hT0]
    apply Real.exp_le_exp.mpr; nlinarith
  · have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + ψ * Real.log T / (2 * π))
    have h2 : ψ * Real.log T / (2 * π) ≤ Real.log T := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
    linarith
  · have h1 : Real.log (T + 5) ≤ 2 * Real.log T := by
      have : Real.log (T + 5) ≤ Real.log (2 * T) := Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) hT0.ne'] at this
      have : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
      linarith
    have h2 : 2 * T + 5 ≤ 3 * T := by linarith
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ T + 5)
    nlinarith

theorem pow_id1 {T ψ : ℝ} (hT0 : 0 < T) : T ^ (1 / 2 : ℝ) / T ^ 2 * T ^ ψ * T = T ^ (ψ - 1 / 2) := by
  have h : T ^ (ψ - 1 / 2) = T ^ ((1 / 2 : ℝ) + ψ + 1 - 2) := by congr 1; ring
  rw [h, Real.rpow_sub hT0, Real.rpow_add hT0, Real.rpow_add hT0, Real.rpow_one, Real.rpow_two]
  ring

theorem pow_id2 {T ψ δ : ℝ} (hT0 : 0 < T) : T ^ (δ - 1) * T ^ ψ * T = T ^ (ψ + δ) := by
  have h : T ^ (ψ + δ) = T ^ ((δ - 1) + ψ + 1) := by congr 1; ring
  rw [h, Real.rpow_add hT0, Real.rpow_add hT0, Real.rpow_one]

theorem E_bounds {ψ T K δ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) (hT : 5 ≤ T) (hK : 0 ≤ K) (hδ : 0 < δ) :
    2 * Real.exp (ψ * Real.log T / 2) * (2 * π / (ψ * Real.log T)) ^ 2 + K * (2 * π / (ψ * Real.log T)) ≤
        (2 * (2 * π / ψ) ^ 2 + K * (2 * π / ψ)) * T ^ (1 / 2 : ℝ) ∧
      K * (2 * π / (ψ * Real.log T)) ^ 2 * (1 + 2 / δ + Real.log (1 + ψ * Real.log T / (2 * π))) ≤
        K * (2 * π / ψ) ^ 2 * (2 + 2 / δ) * Real.log T := by
  obtain ⟨hL1, hϱ, hexp, hℓ, -⟩ := crude_T hψ hψ1 hT
  have hT1 : 1 ≤ T := by linarith
  have hL : 0 < Real.log T := by linarith
  have hϱ0 : 0 < 2 * π / (ψ * Real.log T) := by positivity
  have hϱ2 : (2 * π / (ψ * Real.log T)) ^ 2 ≤ (2 * π / ψ) ^ 2 := pow_le_pow_left₀ hϱ0.le hϱ 2
  have hs : 1 ≤ T ^ (1 / 2 : ℝ) := Real.one_le_rpow hT1 (by norm_num)
  have hℓ0 : 0 ≤ Real.log (1 + ψ * Real.log T / (2 * π)) := Real.log_nonneg (by
    have : 0 ≤ ψ * Real.log T / (2 * π) := by positivity
    linarith)
  constructor
  · have a1 : 2 * Real.exp (ψ * Real.log T / 2) * (2 * π / (ψ * Real.log T)) ^ 2 ≤
        2 * T ^ (1 / 2 : ℝ) * (2 * π / ψ) ^ 2 :=
      mul_le_mul (by linarith) hϱ2 (by positivity) (by positivity)
    have a2 : K * (2 * π / (ψ * Real.log T)) ≤ K * (2 * π / ψ) * T ^ (1 / 2 : ℝ) := by
      calc K * (2 * π / (ψ * Real.log T)) ≤ K * (2 * π / ψ) := mul_le_mul_of_nonneg_left hϱ hK
        _ ≤ K * (2 * π / ψ) * T ^ (1 / 2 : ℝ) := le_mul_of_one_le_right (by positivity) hs
    have : (2 * (2 * π / ψ) ^ 2 + K * (2 * π / ψ)) * T ^ (1 / 2 : ℝ) =
        2 * T ^ (1 / 2 : ℝ) * (2 * π / ψ) ^ 2 + K * (2 * π / ψ) * T ^ (1 / 2 : ℝ) := by ring
    linarith
  · have hbr : 1 + 2 / δ + Real.log (1 + ψ * Real.log T / (2 * π)) ≤ (2 + 2 / δ) * Real.log T := by
      have : 0 ≤ 2 / δ := by positivity
      nlinarith
    calc K * (2 * π / (ψ * Real.log T)) ^ 2 * (1 + 2 / δ + Real.log (1 + ψ * Real.log T / (2 * π)))
        ≤ K * (2 * π / ψ) ^ 2 * ((2 + 2 / δ) * Real.log T) := by gcongr
      _ = _ := by ring

theorem err_alg {T ψ δ Cx E₁ E₂ N c₁ c₂ c₃ Lg : ℝ} (hT0 : 0 < T) (hCx : 0 ≤ Cx) (hE₁ : 0 ≤ E₁)
    (hE₂ : 0 ≤ E₂) (hN : 0 ≤ N) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hLg : 0 ≤ Lg)
    (hE₁' : E₁ ≤ c₁ * T ^ (1 / 2 : ℝ)) (hE₂' : E₂ ≤ c₂ * Lg) (hN' : N ≤ c₃ * T * Lg) :
    Cx * T ^ ψ * ((E₁ / T ^ 2 + E₂ * T ^ (δ - 1)) * N) ≤
      Cx * (c₁ * c₃ * T ^ (ψ - 1 / 2) * Lg + c₂ * c₃ * T ^ (ψ + δ) * Lg ^ 2) := by
  have hTψ : 0 ≤ T ^ ψ := Real.rpow_nonneg hT0.le ψ
  have hTd : 0 ≤ T ^ (δ - 1) := Real.rpow_nonneg hT0.le _
  have h1 : E₁ / T ^ 2 + E₂ * T ^ (δ - 1) ≤ c₁ * T ^ (1 / 2 : ℝ) / T ^ 2 + c₂ * Lg * T ^ (δ - 1) :=
    add_le_add (div_le_div_of_nonneg_right hE₁' (by positivity)) (mul_le_mul_of_nonneg_right hE₂' hTd)
  have h0 : 0 ≤ E₁ / T ^ 2 + E₂ * T ^ (δ - 1) := by positivity
  calc Cx * T ^ ψ * ((E₁ / T ^ 2 + E₂ * T ^ (δ - 1)) * N)
      ≤ Cx * T ^ ψ * ((c₁ * T ^ (1 / 2 : ℝ) / T ^ 2 + c₂ * Lg * T ^ (δ - 1)) * (c₃ * T * Lg)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul h1 hN' hN (le_trans h0 h1)
    _ = Cx * (c₁ * c₃ * (T ^ (1 / 2 : ℝ) / T ^ 2 * T ^ ψ * T) * Lg +
          c₂ * c₃ * (T ^ (δ - 1) * T ^ ψ * T) * Lg ^ 2) := by ring
    _ = _ := by rw [pow_id1 hT0, pow_id2 hT0]

theorem final_arith {ε T Lg c₀ G1 c₄ : ℝ} (hε : 0 < ε) (hT0 : 0 < T) (hL1 : 1 ≤ Lg)
    (h0 : c₀ ≤ ε / (12 * π) * T) (hG1 : G1 ≤ 2 * (ε / (12 * π) * T * Lg))
    (hc4 : c₄ ≤ ε / (12 * π) * Lg) :
    -(ε * (T * Lg / (2 * π))) ≤ -(c₀ + G1 + c₄ * T) := by
  set ε' := ε / (12 * π)
  have hε' : 0 < ε' := by positivity
  have a0 : c₀ ≤ ε' * T * Lg := le_trans h0 (le_mul_of_one_le_right (by positivity) hL1)
  have a4 : c₄ * T ≤ ε' * T * Lg := by
    have := mul_le_mul_of_nonneg_right hc4 hT0.le; linarith
  have hfin : ε' * T * Lg * 4 ≤ ε * (T * Lg / (2 * π)) := by
    have hTL : 0 ≤ T * Lg := by positivity
    have e : ε' * T * Lg * 4 = ε * (T * Lg) / (3 * π) := by simp only [ε']; field_simp; ring
    rw [e, show ε * (T * Lg / (2 * π)) = ε * (T * Lg) / (2 * π) by ring]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith [Real.pi_pos]
  linarith

set_option maxHeartbeats 2000000 in

theorem loc_smooth_aux (hRH : RiemannHypothesis) (w : TMA.HeightWeight) (W : Fin ν → Window)
    {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1) {nL : ℕ} (L : Fin nL → Letter) (hL : ∀ i, (L i).Regular)
    (ι : Type) [Fintype ι] (x : ι → Loc nL) (hx : ∀ i, lpLenLE L (x i).p 1)
    (H : Matrix (Fin ν × ι) (Fin ν × ι) ℝ) (hH : H.PosSemidef)
    (μ : ℕ) (χ : ℕ → ℝ) (hχ : ∀ m, 0 ≤ χ m ∧ χ m ≤ 1) (hχμ : ∀ m, m < μ → χ m = 0) :
    MomentNonneg w (fun T z =>
      χ (Zeta23.zeroMult z) * locForm W ψ T μ H (fun i => (x i).eval L ψ T z) z) := by
  classical
  intro ε hε

  obtain ⟨K, hK, hErr⟩ := Mfull_err hRH
  obtain ⟨A₀, hA₀, hcnt⟩ := count_le
  obtain ⟨Cw, hCw, hcwev⟩ := sum_cw_le hRH w
  obtain ⟨B, hB0, hB⟩ := h_small' w
  obtain ⟨Ch, hCh, hhl⟩ := h_large w
  obtain ⟨Kd, hKd, hdy⟩ := dyadic_tail w hCh hhl

  choose Cs Ts hCs hTs using fun i => loc_sup L hL hψ hψ1 (x i).p (hx i)
  choose Cm Tm hCm hTm using fun i => loc_mean_square hRH w L hL hψ hψ1 (x i).p (hx i)
  set Cx := ∑ i, Cs i ^ 2
  set CX := ∑ i, Cm i
  have hCx : 0 ≤ Cx := by positivity
  have hCX : 0 ≤ CX := Finset.sum_nonneg fun i _ => hCm i
  have hevnorm : ∀ i T (z : ℂ), ‖(x i).eval L ψ T z‖ = ‖lpEval L ψ T z (x i).p‖ := by
    intro i T z; unfold Loc.eval; split_ifs <;> simp [norm_star]

  set cG := ∑ j, ∑ k, ‖Gmat W ψ j k‖
  set A := ∑ j, ∑ k, (π * (W j).bvNorm) * (π * (W k).bvNorm)
  set Hs := ∑ p, ∑ q, |H p q|
  set trH := H.trace
  have hBV : ∀ j, 0 ≤ (W j).bvNorm := fun j => (W j).bvNorm_nonneg
  have hcG : 0 ≤ cG := by positivity
  have hA : 0 ≤ A := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => by
    have := hBV j; have := hBV k; positivity
  have hHs : 0 ≤ Hs := by positivity
  have htr : 0 ≤ trH := hH.trace_nonneg
  set Mc := ∑ j, ∑ k, (2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm * (1 + 2 * (2 * Real.log 4 + 16)) +
    μ * (W j).bvNorm * (W k).bvNorm)
  have hψi : 0 < ψ⁻¹ := inv_pos.mpr hψ
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hMc : 0 ≤ Mc := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => by
    have := hBV j; have := hBV k; positivity
  set δ := (1 - ψ) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hδ1 : δ ≤ 1 := by rw [hδdef]; linarith
  set T₀ := ∑ i, |Ts i| + ∑ i, |Tm i| + 5
  have hTs₀ : ∀ i, Ts i ≤ T₀ := fun i => by
    have h1 := Finset.single_le_sum (f := fun i => |Ts i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ i, |Tm i| := by positivity
    linarith [le_abs_self (Ts i)]
  have hTm₀ : ∀ i, Tm i ≤ T₀ := fun i => by
    have h1 := Finset.single_le_sum (f := fun i => |Tm i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ i, |Ts i| := by positivity
    linarith [le_abs_self (Tm i)]
  have hT₀5 : 5 ≤ T₀ := by
    have : 0 ≤ ∑ i, |Ts i| + ∑ i, |Tm i| := by positivity
    simp only [T₀]; linarith

  set N₂ := (2 * 2 + 5) * A₀ * Real.log (2 + 5)
  set c₀ := N₂ * (4 * B) * (Hs * Mc * Cx)
  set c₁ := 2 * (2 * π / ψ) ^ 2 + K * (2 * π / ψ)
  set c₂ := K * (2 * π / ψ) ^ 2 * (2 + 2 / δ)
  set c₃ := B * (6 * A₀) + Cw
  set c₄ := trH * cG * Kd * Ch * CX
  have hN₂ : 0 ≤ N₂ := by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2 + 5); positivity
  have hc₀ : 0 ≤ c₀ := by positivity
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  have hc₃ : 0 ≤ c₃ := by positivity
  have hc₄ : 0 ≤ c₄ := by positivity
  set ε' := ε / (12 * π)
  have hε' : 0 < ε' := by positivity

  have ev0 := eventually_small (a := 0) (by norm_num) c₀ 0 hε'
  have ev1 := eventually_small (a := ψ - 1 / 2) (by linarith) (trH * A * Cx * (c₁ * c₃)) 0 hε'
  have ev2 := eventually_small (a := ψ + δ) (by rw [hδdef]; linarith) (trH * A * Cx * (c₂ * c₃)) 1 hε'
  have ev3 := Real.tendsto_log_atTop.eventually_ge_atTop (c₄ / ε')
  filter_upwards [eventually_ge_atTop T₀, hcwev, ev0, ev1, ev2, ev3] with T hT hcwT h0 h1 h2 h3
  have hT5 : 5 ≤ T := le_trans hT₀5 hT
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  obtain ⟨hL1, hϱ, hexp, hℓ, hNc⟩ := crude_T hψ hψ1.le hT5
  set Lg := Real.log T
  have hTψ2 : 1 ≤ T ^ (ψ / 2) := Real.one_le_rpow hT1.le (by positivity)
  have hsq : ∀ i (z : Zeta23.zetaZeroConfig.carrier), ‖(x i).eval L ψ T z‖ ^ 2 ≤ Cs i ^ 2 * T ^ ψ := by
    intro i z
    have hre : (z : ℂ).re = 1 / 2 := Zeta23.RH_implies_on_line hRH z.2
    rw [hevnorm]
    have h := hTs i T (le_trans (hTs₀ i) hT) (z : ℂ) hre
    have hp : (T ^ (ψ / 2)) ^ 2 = T ^ ψ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; norm_num
    calc ‖lpEval L ψ T (z : ℂ) (x i).p‖ ^ 2 ≤ (Cs i * T ^ (ψ / 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = Cs i ^ 2 * T ^ ψ := by rw [mul_pow, hp]
  set X : Zeta23.zetaZeroConfig.carrier → ℝ := fun z => ∑ i, ‖(x i).eval L ψ T z‖ ^ 2
  have hX0 : ∀ z, 0 ≤ X z := fun z => by positivity
  have hXb : ∀ z, X z ≤ Cx * T ^ ψ := fun z => by
    simp only [X, Cx, Finset.sum_mul]; exact Finset.sum_le_sum fun i _ => hsq i z
  have hMo : ∀ (z : Zeta23.zetaZeroConfig.carrier) j k,
      ‖(Mo W ψ T z - (μ : ℂ) • ccStar W) j k‖ ≤ Mc * T ^ (ψ / 2) := by
    intro z j k
    have hre : (z : ℂ).re = 1 / 2 := Zeta23.RH_implies_on_line hRH z.2
    refine (norm_Mo_sub_le W hψ hT1 μ hre j k).trans ?_
    have hsqrt : Real.sqrt (T ^ ψ) = T ^ (ψ / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0.le]; ring_nf
    rw [hsqrt]
    set c := 2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm
    have hc : 0 ≤ c := by have := hBV j; have := hBV k; positivity
    have hterm : c * (1 + 2 / Lg * ((2 * Real.log 4 + 16) * T ^ (ψ / 2))) + μ * (W j).bvNorm * (W k).bvNorm ≤
        (c * (1 + 2 * (2 * Real.log 4 + 16)) + μ * (W j).bvNorm * (W k).bvNorm) * T ^ (ψ / 2) := by
      have h2L : 2 / Lg ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      have hμ0 : 0 ≤ (μ : ℝ) * (W j).bvNorm * (W k).bvNorm := by have := hBV j; have := hBV k; positivity
      have hA4 : 0 ≤ 2 * Real.log 4 + 16 := by positivity
      have : 2 / Lg * ((2 * Real.log 4 + 16) * T ^ (ψ / 2)) ≤ 2 * (2 * Real.log 4 + 16) * T ^ (ψ / 2) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left this hc]
    refine hterm.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hj := Finset.single_le_sum (f := fun j => ∑ k, (2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm *
      (1 + 2 * (2 * Real.log 4 + 16)) + μ * (W j).bvNorm * (W k).bvNorm)) (fun j _ =>
        Finset.sum_nonneg fun k _ => by have := hBV j; have := hBV k; positivity) (Finset.mem_univ j)
    have hk := Finset.single_le_sum (f := fun k => (2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm *
      (1 + 2 * (2 * Real.log 4 + 16)) + μ * (W j).bvNorm * (W k).bvNorm)) (fun k _ => by
        have := hBV j; have := hBV k; positivity) (Finset.mem_univ k)
    exact hk.trans hj
  set f : Zeta23.zetaZeroConfig.carrier → ℝ := fun z =>
    χ (Zeta23.zeroMult z) * locForm W ψ T μ H (fun i => (x i).eval L ψ T z) z
  have hfb : ∀ z, |f z| ≤ Hs * (Mc * T ^ (ψ / 2)) * (Cx * T ^ ψ) := by
    intro z
    obtain ⟨hχ0, hχ1⟩ := hχ (Zeta23.zeroMult z)
    have hlf := abs_locForm_le W ψ T μ H (fun i => (x i).eval L ψ T z) z (hMo z)
    simp only [f, abs_mul, abs_of_nonneg hχ0]
    have hl0 := abs_nonneg (locForm W ψ T μ H (fun i => (x i).eval L ψ T z) z)
    calc χ (Zeta23.zeroMult z) * |locForm W ψ T μ H (fun i => (x i).eval L ψ T z) z|
        ≤ 1 * |locForm W ψ T μ H (fun i => (x i).eval L ψ T z) z| := by gcongr
      _ ≤ Hs * (Mc * T ^ (ψ / 2)) * X z := by rw [one_mul]; exact hlf
      _ ≤ Hs * (Mc * T ^ (ψ / 2)) * (Cx * T ^ ψ) := by gcongr; exact hXb z
  have hcw0 : ∀ z : Zeta23.zetaZeroConfig.carrier, 0 ≤ TMA.cw w.h T z := fun z =>
    mul_nonneg (Nat.cast_nonneg _) (w.h_nonneg _)
  have hsumm : Summable fun z : Zeta23.zetaZeroConfig.carrier => TMA.cw w.h T z * f z := by
    refine ((TMA.summable_cw hRH w hT0).mul_right (Hs * (Mc * T ^ (ψ / 2)) * (Cx * T ^ ψ))).of_norm_bounded
      fun z => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hcw0 z)]
    exact mul_le_mul_of_nonneg_left (hfb z) (hcw0 z)
  refine ⟨_, hsumm.hasSum, ?_⟩

  set G1 := trH * A * Cx * (c₁ * c₃ * T ^ (ψ - 1 / 2) * Lg + c₂ * c₃ * T ^ (ψ + δ) * Lg ^ 2)
  have hlamγ : ∀ γ : ℝ, lambdaGamma T γ = Real.log (|γ| / (2 * π)) / Lg := fun γ => by
    rw [lambdaGamma, ← Real.log_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  have hfin : ∀ s : Finset Zeta23.zetaZeroConfig.carrier,
      -(c₀ + G1 + c₄ * T) ≤ ∑ z ∈ s, TMA.cw w.h T z * f z := by
    intro s
    rw [← Finset.sum_filter_add_sum_filter_not s (fun z : Zeta23.zetaZeroConfig.carrier => |(z : ℂ).im| < 2)]
    set s₁ := s.filter (fun z : Zeta23.zetaZeroConfig.carrier => |(z : ℂ).im| < 2)
    set s₂ := s.filter (fun z : Zeta23.zetaZeroConfig.carrier => ¬ |(z : ℂ).im| < 2)

    have hlow : -c₀ ≤ ∑ z ∈ s₁, TMA.cw w.h T z * f z := by
      set Bcr := Hs * (Mc * T ^ (ψ / 2)) * (Cx * T ^ ψ)
      have hpt : ∀ z ∈ s₁, -(Bcr * (4 * B / T ^ 2) * (Zeta23.zeroMult (z : ℂ) : ℝ)) ≤ TMA.cw w.h T z * f z := by
        intro z hz
        have hz2 := (Finset.mem_filter.mp hz).2
        have hx1 : |(z : ℂ).im / T| ≤ 1 := by rw [abs_div, abs_of_pos hT0, div_le_one hT0]; linarith
        have hcwz : TMA.cw w.h T z ≤ (Zeta23.zeroMult (z : ℂ) : ℝ) * (4 * B / T ^ 2) := by
          unfold TMA.cw
          refine mul_le_mul_of_nonneg_left ((hB _ hx1).trans ?_) (Nat.cast_nonneg _)
          rw [div_pow, mul_div_assoc']
          apply div_le_div_of_nonneg_right _ (by positivity)
          have : ((z : ℂ).im) ^ 2 ≤ 4 := by nlinarith [sq_abs (z : ℂ).im, abs_nonneg (z : ℂ).im]
          nlinarith
        have h1 := neg_abs_le (f z)
        have h2 := hfb z
        have hB0' : 0 ≤ Bcr := by positivity
        calc -(Bcr * (4 * B / T ^ 2) * (Zeta23.zeroMult (z : ℂ) : ℝ)) ≤ -(TMA.cw w.h T z * Bcr) := by
              nlinarith [hcw0 z]
          _ ≤ TMA.cw w.h T z * f z := by nlinarith [hcw0 z]
      have hcnt2 := hcnt 2 (by norm_num) s₁ fun z hz => (Finset.mem_filter.mp hz).2.le
      refine le_trans ?_ (Finset.sum_le_sum hpt)
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum, neg_le_neg_iff]
      have hTψ : T ^ (ψ / 2) * T ^ ψ ≤ T ^ 2 := by
        have a1 : T ^ (ψ / 2) ≤ T := by
          have := Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith : ψ / 2 ≤ 1); rwa [Real.rpow_one] at this
        have a2 : T ^ ψ ≤ T := by
          have := Real.rpow_le_rpow_of_exponent_le hT1.le hψ1.le; rwa [Real.rpow_one] at this
        nlinarith [Real.rpow_nonneg hT0.le (ψ / 2), Real.rpow_nonneg hT0.le ψ]
      calc Bcr * (4 * B / T ^ 2) * ∑ z ∈ s₁, (Zeta23.zeroMult (z : ℂ) : ℝ)
          ≤ Bcr * (4 * B / T ^ 2) * N₂ := by
            exact mul_le_mul_of_nonneg_left hcnt2 (by positivity)
        _ = N₂ * (4 * B) * (Hs * Mc * Cx) * (T ^ (ψ / 2) * T ^ ψ / T ^ 2) := by simp only [Bcr]; ring
        _ ≤ N₂ * (4 * B) * (Hs * Mc * Cx) * 1 := by
            gcongr; rw [div_le_one (by positivity)]; exact hTψ
        _ = c₀ := by simp only [c₀]; ring

    have hpt2 : ∀ z ∈ s₂, -(trH * cG * (TMA.cw w.h T z * (X z * max (lambdaGamma T (z : ℂ).im - 1) 0)) +
        trH * A * (TMA.cw w.h T z * (X z * errProf K ψ T (z : ℂ).im))) ≤ TMA.cw w.h T z * f z := by
      intro z hz
      have hγ : 2 ≤ |(z : ℂ).im| := not_lt.mp (Finset.mem_filter.mp hz).2
      have hE : ∀ j k, ‖Emat W ψ T (lambdaGamma T (z : ℂ).im) z j k‖ ≤
          (π * (W j).bvNorm) * (π * (W k).bvNorm) * errProf K ψ T (z : ℂ).im := fun j k => by
        unfold Emat; rw [Matrix.of_apply]; exact hErr W j k hψ hT1 z hγ
      have h := pointwise_lower W hψ hT1 hK μ χ hχ hχμ H hH (fun i => (x i).eval L ψ T z) z hγ hE
      have h' := mul_le_mul_of_nonneg_left h (hcw0 z)
      simp only [f]
      refine le_trans (le_of_eq ?_) h'
      simp only [X]; ring
    have hhigh : -(trH * cG * (Kd * Ch * CX * T) + G1) ≤ ∑ z ∈ s₂, TMA.cw w.h T z * f z := by
      refine le_trans ?_ (Finset.sum_le_sum hpt2)
      rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, neg_le_neg_iff]

      have hii : ∑ z ∈ s₂, TMA.cw w.h T z * (X z * max (lambdaGamma T (z : ℂ).im - 1) 0) ≤ Kd * Ch * CX * T := by
        rw [← Finset.sum_filter_add_sum_filter_not s₂
          (fun z : Zeta23.zetaZeroConfig.carrier => 2 * π * T < |(z : ℂ).im|)]
        have hzero : ∑ z ∈ s₂.filter (fun z : Zeta23.zetaZeroConfig.carrier => ¬ 2 * π * T < |(z : ℂ).im|),
            TMA.cw w.h T z * (X z * max (lambdaGamma T (z : ℂ).im - 1) 0) = 0 := by
          refine Finset.sum_eq_zero fun z hz => ?_
          have h1 := not_lt.mp (Finset.mem_filter.mp hz).2
          have hγ : 2 ≤ |(z : ℂ).im| := not_lt.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
          have hlam : lambdaGamma T (z : ℂ).im ≤ 1 := by
            rw [hlamγ, div_le_one (by linarith)]
            apply Real.log_le_log (by positivity)
            rw [div_le_iff₀ (by positivity)]; linarith
          rw [max_eq_right (by linarith), mul_zero, mul_zero]
        rw [hzero, add_zero]
        have hmean : ∀ U ≥ T, ∀ S : Finset Zeta23.zetaZeroConfig.carrier,
            (∀ z ∈ S, U ≤ |(z : ℂ).im| ∧ |(z : ℂ).im| ≤ 2 * U) →
              ∑ z ∈ S, (Zeta23.zeroMult (z : ℂ) : ℝ) * X z ≤ CX * U * Real.log U := by
          intro U hU S hS
          simp only [X, Finset.mul_sum]
          rw [Finset.sum_comm]
          simp only [CX, Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ => ?_
          have := hTm i T (le_trans (hTm₀ i) hT) U hU S hS
          simp only [hevnorm] at *
          exact this
        have := hdy (T := T) (CQ := CX) (by linarith) hCX X hX0 hmean
          (s₂.filter (fun z : Zeta23.zetaZeroConfig.carrier => 2 * π * T < |(z : ℂ).im|))
          (fun z hz => (Finset.mem_filter.mp hz).2)
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun z hz => ?_)) this
        have h1 := (Finset.mem_filter.mp hz).2
        have hγ0 : 0 < |(z : ℂ).im| := by have := Real.pi_pos; nlinarith
        have hlam : 1 ≤ lambdaGamma T (z : ℂ).im := by
          rw [hlamγ, le_div_iff₀ (by linarith), one_mul]
          apply Real.log_le_log hT0
          rw [le_div_iff₀ (by positivity)]; linarith
        rw [max_eq_left (by linarith), hlamγ]

      have hi : ∑ z ∈ s₂, TMA.cw w.h T z * (X z * errProf K ψ T (z : ℂ).im) ≤
          Cx * (c₁ * c₃ * T ^ (ψ - 1 / 2) * Lg + c₂ * c₃ * T ^ (ψ + δ) * Lg ^ 2) := by
        set E₁ := 2 * Real.exp (ψ * Lg / 2) * (2 * π / (ψ * Lg)) ^ 2 + K * (2 * π / (ψ * Lg))
        set E₂ := K * (2 * π / (ψ * Lg)) ^ 2 * (1 + 2 / δ + Real.log (1 + ψ * Lg / (2 * π)))
        obtain ⟨hE₁', hE₂'⟩ := E_bounds (K := K) (δ := δ) hψ hψ1.le hT5 hK hδ
        have hE₁ : 0 ≤ E₁ := by positivity
        have hE₂ : 0 ≤ E₂ := by
          have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + ψ * Lg / (2 * π) by
            have : 0 ≤ ψ * Lg / (2 * π) := by positivity
            linarith)
          positivity
        have hsplit : ∀ z ∈ s₂, TMA.cw w.h T z * (X z * errProf K ψ T (z : ℂ).im) ≤
            Cx * T ^ ψ * (TMA.cw w.h T z * (E₁ / ((z : ℂ).im) ^ 2 + E₂ * |(z : ℂ).im| ^ (δ - 1))) := by
          intro z hz
          have hγ : 2 ≤ |(z : ℂ).im| := not_lt.mp (Finset.mem_filter.mp hz).2
          have he := errProf_split hK hψ hT1 hγ hδ hδ1
          have he0 := errProf_nonneg hK hψ hT1 hγ
          calc TMA.cw w.h T z * (X z * errProf K ψ T (z : ℂ).im)
              ≤ TMA.cw w.h T z * (Cx * T ^ ψ * (E₁ / ((z : ℂ).im) ^ 2 + E₂ * |(z : ℂ).im| ^ (δ - 1))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul (hXb z) he he0 (by positivity)) (hcw0 z)
            _ = _ := by ring
        refine (Finset.sum_le_sum hsplit).trans ?_
        rw [← Finset.mul_sum]
        have hS := sum_errProf_le w hB0 hB (by linarith) hδ hδ1 hE₁ hE₂
          (hcnt T hT0.le) (fun s => hcwT s) s₂ (fun z hz => not_lt.mp (Finset.mem_filter.mp hz).2)
        refine (mul_le_mul_of_nonneg_left hS (by positivity)).trans ?_
        have hNc' : B * ((2 * T + 5) * A₀ * Real.log (T + 5)) + Cw * T * Lg ≤ c₃ * T * Lg := by
          have := mul_le_mul_of_nonneg_left hNc (by positivity : (0 : ℝ) ≤ B * A₀)
          have e : c₃ * T * Lg = B * A₀ * (6 * T * Lg) + Cw * T * Lg := by simp only [c₃]; ring
          rw [e]
          have e2 : B * ((2 * T + 5) * A₀ * Real.log (T + 5)) = B * A₀ * ((2 * T + 5) * Real.log (T + 5)) := by
            ring
          linarith
        have hN0 : 0 ≤ B * ((2 * T + 5) * A₀ * Real.log (T + 5)) + Cw * T * Lg := by
          have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ T + 5)
          have := Real.log_nonneg hT1.le
          positivity
        exact err_alg hT0 hCx hE₁ hE₂ hN0 hc₁ hc₂ (by linarith) hE₁' hE₂' hNc'
      have a1 := mul_le_mul_of_nonneg_left hii (by positivity : 0 ≤ trH * cG)
      have a2 := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ trH * A)
      have e : trH * A * (Cx * (c₁ * c₃ * T ^ (ψ - 1 / 2) * Lg + c₂ * c₃ * T ^ (ψ + δ) * Lg ^ 2)) = G1 := by
        simp only [G1]; ring
      rw [e] at a2
      exact add_le_add a1 a2
    have := add_le_add hlow hhigh
    have e : c₄ * T = trH * cG * (Kd * Ch * CX * T) := by simp only [c₄]; ring
    rw [e]
    linarith
  have hv : -(c₀ + G1 + c₄ * T) ≤ ∑' z : Zeta23.zetaZeroConfig.carrier, TMA.cw w.h T z * f z :=
    ge_of_tendsto hsumm.hasSum (Eventually.of_forall hfin)
  refine le_trans ?_ hv
  have h0' : c₀ ≤ ε' * T := by simpa using h0
  have h1' : trH * A * Cx * (c₁ * c₃) * T ^ (ψ - 1 / 2) ≤ ε' * T := by simpa using h1
  have h2' : trH * A * Cx * (c₂ * c₃) * T ^ (ψ + δ) * Lg ≤ ε' * T := by simpa using h2
  have hc4 : c₄ ≤ ε' * Lg := by rw [div_le_iff₀ hε'] at h3; linarith
  have hG1 : G1 ≤ 2 * (ε' * T * Lg) := by
    have a1 := mul_le_mul_of_nonneg_right h1' (by linarith : (0 : ℝ) ≤ Lg)
    have a2 := mul_le_mul_of_nonneg_right h2' (by linarith : (0 : ℝ) ≤ Lg)
    have e : G1 = trH * A * Cx * (c₁ * c₃) * T ^ (ψ - 1 / 2) * Lg +
        trH * A * Cx * (c₂ * c₃) * T ^ (ψ + δ) * Lg * Lg := by simp only [G1]; ring
    rw [e]; linarith
  exact final_arith hε hT0 hL1 h0' hG1 hc4

end WPA

end Distinct67
end
end Src_Distinct67_WPA_LocSmooth
