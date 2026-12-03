/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Forward means of the short detectors against squarefree kernel polynomials, under RH.
   For the unmarked short detector `d` of grade `c ≤ 4` and taper power `j + 1` (length
   `θ = ψ (1/2 - c/10)`) and a bounded kernel `K` in `r` prime variables supported on
   `∑ u_i ≤ R` with `θ + R < 1/2`, the mean of `Re (d · X_K)` over the zeros (no conjugation)
   tends to
   * `r = 1`: `∫ K(u) u (u/2 - 1) du - θ/(j+2) ∫ K(u) u du`;
   * `r = 2` (symmetric `K`): `(1/2) ∫∫ K(u,v) u v du dv`;
   * `r ≥ 3`: `0`.
   Proof. The primes below `T^δ(T)`, `δ(T) = 9 log(1 + log T) / log T`, are cut from the kernel
   polynomial by Cauchy-Schwarz and the mean value theorem over the zeros (`ShortTiny`). The
   product of the mollifier with the rest is split by coprimality (`ShortProduct`): the
   collisions carry a prime at least `T^δ` twice and have zero mean by the first-moment
   reduction for arbitrary bounded coefficients (`collision_zero`); the coprime part is a
   weighted Möbius mollifier of length `θ + R` and its mean is the limit of a finite main term
   (`squarefree_limit`), evaluated by Mertens sums (`ShortMainLimit`). -/
import ShortMainLimit
noncomputable section
open MeasureTheory Filter Topology Distinct67 Polynomial FortyBoxMarked FortyBoxMarked.Mixed
open BHB (Krange ymol)
open scoped BigOperators
namespace Frontier580
set_option maxRecDepth 100000

/-! ### The cut exponent -/

/-- Exponent of the small-prime cut: the cut is at `T^δ(T) = (1 + log T)^9`. -/
def cutExp (T : ℝ) : ℝ := 9 * Real.log (1 + Real.log T) / Real.log T

theorem tendsto_one_add_log : Tendsto (fun T : ℝ => 1 + Real.log T) atTop atTop :=
  tendsto_atTop_add_const_left _ 1 Real.tendsto_log_atTop

theorem tendsto_ratio : Tendsto (fun T : ℝ => (1 + Real.log T) / Real.log T) atTop (𝓝 1) := by
  have hinv : Tendsto (fun T : ℝ => (Real.log T)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have h := hinv.add_const 1
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  have hL : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  field_simp

theorem cutExp_saving :
    Tendsto (fun T : ℝ => T ^ (-cutExp T) * (1 + Real.log T) ^ 8) atTop (𝓝 0) := by
  have h : Tendsto (fun T : ℝ => (1 + Real.log T)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_one_add_log
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  have hT0 : (0:ℝ) < T := by linarith
  have hL : 0 < Real.log T := Real.log_pos hT
  have h1 : (0:ℝ) < 1 + Real.log T := by linarith
  have e : T ^ cutExp T = (1 + Real.log T) ^ 9 := by
    rw [Real.rpow_def_of_pos hT0, cutExp]
    have : Real.log T * (9 * Real.log (1 + Real.log T) / Real.log T) =
        ((9:ℕ):ℝ) * Real.log (1 + Real.log T) := by
      push_cast; field_simp
    rw [this, Real.exp_nat_mul, Real.exp_log h1]
  rw [Real.rpow_neg hT0.le, e]
  field_simp

theorem cutExp_zero : Tendsto cutExp atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h2 := h1.comp tendsto_one_add_log
  have h3 := ((h2.mul tendsto_ratio).const_mul 9)
  rw [zero_mul, mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  have hL : 0 < Real.log T := Real.log_pos hT
  have h1' : (0:ℝ) < 1 + Real.log T := by linarith
  simp only [Function.comp_apply, cutExp]
  field_simp

theorem cutExp_sq : Tendsto (fun T : ℝ => cutExp T ^ 2 * (1 + Real.log T)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero
  have h2 := h1.comp tendsto_one_add_log
  have h3 := ((h2.mul (tendsto_ratio.pow 2)).const_mul 81)
  rw [one_pow, mul_one, mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  have hL : 0 < Real.log T := Real.log_pos hT
  have h1' : (0:ℝ) < 1 + Real.log T := by linarith
  simp only [Function.comp_apply, cutExp]
  field_simp
  ring

/-! ### Assembly -/

theorem abs_kernCoef_le_const {r : ℕ} {K : (Fin r → ℝ) → ℝ} {A R T : ℝ} (hA : 0 ≤ A)
    (hK : ∀ u, |K u| ≤ A) (hKR : ∀ u, K u ≠ 0 → ∑ i, u i ≤ R) (hR1 : R ≤ 1) (hT : 1 < T) (m : ℕ) :
    |WPD.kernCoef r K T m| ≤ A := by
  by_cases h0 : WPD.kernCoef r K T m = 0
  · rw [h0, abs_zero]; exact hA
  · have hmem : m ∈ Krange R T := WPD.XuAux.kernCoef_mem_Icc hKR hT h0
    have hm1 : 1 ≤ m := BHB.Red.one_le_of_mem_Krange hmem
    have hL := Real.log_pos hT
    have hprod : ∏ p ∈ m.primeFactors, un T p ≤ 1 := by
      refine Finset.prod_le_one₀ (fun p _ => un_nonneg' hT p) (fun p hp => ?_)
      have hpm : p ≤ m := Nat.le_of_dvd hm1 (Nat.dvd_of_mem_primeFactors hp)
      have hp0 : (0:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      have h1 : un T m ≤ 1 := un_le_one_of_mem hT hR1 hmem
      have h2 : un T p ≤ un T m := by
        unfold un
        exact div_le_div_of_nonneg_right (Real.log_le_log hp0 (by exact_mod_cast hpm)) hL.le
      linarith
    calc |WPD.kernCoef r K T m| ≤ A * ∏ p ∈ m.primeFactors, un T p :=
          WPD.DeltaAux.abs_kernCoef_le hA hK hT m
      _ ≤ A * 1 := mul_le_mul_of_nonneg_left hprod hA
      _ = A := mul_one A

/-- The forward mean against a squarefree kernel polynomial is the limit of the finite main term
of the squarefree part. -/
theorem forward_kernel_of_main (rh : RiemannHypothesis) (wt : BHB.Weight) {c : ℕ} (hc : c ≤ 4)
    (j : Fin 6) (r : ℕ) (K : (Fin r → ℝ) → ℝ) {A R : ℝ} (hA : 0 ≤ A) (hK : ∀ u, |K u| ≤ A)
    (hR : 0 < R) (hKR : ∀ u, K u ≠ 0 → ∑ i, u i ≤ R)
    (hθR : ((shortTheta c : ℚ) : ℝ) + R < 1 / 2) {v : ℝ}
    (hmain : Tendsto (fun T : ℝ => mainSum ((shortTheta c : ℚ) : ℝ) R T
      (molB j.val ((shortTheta c : ℚ) : ℝ) T)
      (bigCoef (T ^ cutExp T) (WPD.kernCoef r K T))) atTop (𝓝 v)) :
    ForwardKernelLimit wt c j r K v := by
  set θ : ℝ := ((shortTheta c : ℚ) : ℝ) with hθdef
  have hθ : 0 < θ := by rw [hθdef]; exact_mod_cast shortTheta_pos hc
  have hR1 : R < 1 := by linarith
  let b : ℝ → ℕ → ℝ := fun T => molB j.val θ T
  let a : ℝ → ℕ → ℝ := fun T => bigCoef (T ^ cutExp T) (WPD.kernCoef r K T)
  have hb : ∀ᶠ T : ℝ in atTop, ∀ k ∈ Krange θ T, |b T k| ≤ 1 - un T k / θ := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT k hk
    exact abs_molB_le _ hθ hT hk
  have hb1 : ∀ᶠ T : ℝ in atTop, ∀ k ∈ Krange θ T, |b T k| ≤ 1 := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT k hk
    exact abs_molB_le_one _ hθ hT hk
  have hbsq : ∀ᶠ T : ℝ in atTop, ∀ k, b T k ≠ 0 → Squarefree k :=
    Eventually.of_forall fun T k hk => molB_squarefree hk
  have hasq : ∀ᶠ T : ℝ in atTop, ∀ m, a T m ≠ 0 → Squarefree m :=
    Eventually.of_forall fun T m hm =>
      (WPD.DeltaAux.card_of_kernCoef_ne_zero (bigCoef_ne_zero hm).1).1
  have habd : ∀ᶠ T : ℝ in atTop, ∀ m, |a T m| ≤ A * ∏ p ∈ m.primeFactors, un T p := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT m
    exact (abs_bigCoef_le _ _ m).trans (WPD.DeltaAux.abs_kernCoef_le hA hK hT m)
  have ha : ∀ᶠ T : ℝ in atTop, ∀ m, |a T m| ≤ A := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT m
    exact (abs_bigCoef_le _ _ m).trans (abs_kernCoef_le_const hA hK hKR hR1.le hT m)
  have hsupp : ∀ᶠ T : ℝ in atTop, ∀ m, a T m ≠ 0 →
      m.primeFactors.card = r ∧ ∀ p ∈ m.primeFactors, T ^ cutExp T ≤ (p:ℝ) :=
    Eventually.of_forall fun T m hm =>
      ⟨(WPD.DeltaAux.card_of_kernCoef_ne_zero (bigCoef_ne_zero hm).1).2, (bigCoef_ne_zero hm).2⟩
  have hSF := squarefree_limit rh wt hθ hR.le hθR b a hA hb hbsq hasq habd hmain
  have hCol := collision_zero rh wt hθ hR.le hθR r b a hA cutExp cutExp_saving hb1 hasq habd ha
    hsupp
  have hG : MomentLimit wt.toHeightWeight
      (fun T z => (shortDetector c j T z * star (shortDetector c j T z)).re)
      ((shortGramQ c j j : ℚ) : ℝ) :=
    MomentLimit.congr (fun T z => rfl) (short_gram rh wt hc j j)
  have hTiny := tiny_cross_zero rh wt.toHeightWeight hG hA hK hR hR1 hKR cutExp cutExp_sq
  have hsum := (hSF.add hCol).add hTiny
  rw [add_zero, add_zero] at hsum
  refine WPD.DeltaAux.momentLimit_congr_ev ?_ hsum
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT z
  -- the detector as a mollifier polynomial
  have hd : shortDetector c j T z = deriv riemannZeta z *
      (∑ k ∈ Krange θ T, ((b T k : ℝ) : ℂ) * (k : ℂ) ^ (-z)) / (Real.log T : ℂ) := by
    unfold shortDetector physicalDetector
    congr 2
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [bcoefP_eq_molB j.val hθ hT hk]
    simp [Label.weight, b]
  -- the kernel polynomial and its two parts
  have hkm : ∀ n, WPD.kernCoef r K T n ≠ 0 → n ∈ Krange R T := fun n hn =>
    WPD.XuAux.kernCoef_mem_Icc hKR hT hn
  have hXk : WPD.Xpoly (WPD.kernCoef r K T) z =
      ∑ m ∈ Krange R T, ((WPD.kernCoef r K T m : ℝ) : ℂ) * (m : ℂ) ^ (-z) :=
    WPD.XuAux.Xpoly_eq_sum hkm z
  have hXt : WPD.Xpoly (tinyCoef (T ^ cutExp T) (WPD.kernCoef r K T)) z =
      ∑ m ∈ Krange R T, ((tinyCoef (T ^ cutExp T) (WPD.kernCoef r K T) m : ℝ) : ℂ) *
        (m : ℂ) ^ (-z) :=
    WPD.XuAux.Xpoly_eq_sum (fun n hn => hkm n (tinyCoef_ne_zero hn).1) z
  have hsplit : ∑ m ∈ Krange R T, ((WPD.kernCoef r K T m : ℝ) : ℂ) * (m : ℂ) ^ (-z) =
      (∑ m ∈ Krange R T, ((a T m : ℝ) : ℂ) * (m : ℂ) ^ (-z)) +
        ∑ m ∈ Krange R T, ((tinyCoef (T ^ cutExp T) (WPD.kernCoef r K T) m : ℝ) : ℂ) *
          (m : ℂ) ^ (-z) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← add_mul, ← Complex.ofReal_add]
    congr 2
    exact (big_add_tiny _ _ m).symm
  have hps := product_split (θ := θ) (R := R) hT.le (b T) (a T) z
  rw [← Complex.add_re, ← Complex.add_re]
  congr 1
  rw [hXt, hXk, hsplit, hd]
  linear_combination (-(deriv riemannZeta z / (Real.log T : ℂ))) * hps

/-- One-variable kernels. -/
theorem forward_kernel_one (rh : RiemannHypothesis) (wt : BHB.Weight) {c : ℕ} (hc : c ≤ 4)
    (j : Fin 6) (K : (Fin 1 → ℝ) → ℝ) (hK : FnRegular K) {R : ℝ} (hR : 0 < R)
    (hKR : ∀ u, K u ≠ 0 → ∑ i, u i ≤ R) (hθR : ((shortTheta c : ℚ) : ℝ) + R < 1 / 2) :
    ForwardKernelLimit wt c j 1 K
      ((∫ x in Set.Ici (0 : Fin 1 → ℝ), K x * (x 0 * (x 0 / 2 - 1))) -
        ((shortTheta c : ℚ) : ℝ) / ((j.val : ℝ) + 2) *
          ∫ x in Set.Ici (0 : Fin 1 → ℝ), K x * x 0) := by
  obtain ⟨A, hA⟩ := hK.bdd
  have hθ : (0:ℝ) < ((shortTheta c : ℚ) : ℝ) := by exact_mod_cast shortTheta_pos hc
  exact forward_kernel_of_main rh wt hc j 1 K ((abs_nonneg _).trans (hA 0)) hA hR hKR hθR
    (mainSum_one_tendsto j.val hθ hR.le K hK hKR cutExp cutExp_zero)

/-- Two-variable symmetric kernels. -/
theorem forward_kernel_two (rh : RiemannHypothesis) (wt : BHB.Weight) {c : ℕ} (hc : c ≤ 4)
    (j : Fin 6) (K : (Fin 2 → ℝ) → ℝ) (hK : FnRegular K) (hKs : FnSymm K) {R : ℝ} (hR : 0 < R)
    (hKR : ∀ u, K u ≠ 0 → ∑ i, u i ≤ R) (hθR : ((shortTheta c : ℚ) : ℝ) + R < 1 / 2) :
    ForwardKernelLimit wt c j 2 K
      ((2:ℝ)⁻¹ * ∫ x in Set.Ici (0 : Fin 2 → ℝ), K x * (x 0 * x 1)) := by
  obtain ⟨A, hA⟩ := hK.bdd
  have hθ : (0:ℝ) < ((shortTheta c : ℚ) : ℝ) := by exact_mod_cast shortTheta_pos hc
  exact forward_kernel_of_main rh wt hc j 2 K ((abs_nonneg _).trans (hA 0)) hA hR hKR hθR
    (mainSum_two_tendsto j.val hθ hR.le K hK hKs hKR cutExp cutExp_zero)

/-- Kernels in three or more variables: the forward mean is zero. -/
theorem forward_kernel_ge_three (rh : RiemannHypothesis) (wt : BHB.Weight) {c : ℕ} (hc : c ≤ 4)
    (j : Fin 6) {r : ℕ} (hr : 3 ≤ r) (K : (Fin r → ℝ) → ℝ) {A : ℝ} (hK : ∀ u, |K u| ≤ A)
    {R : ℝ} (hR : 0 < R) (hKR : ∀ u, K u ≠ 0 → ∑ i, u i ≤ R)
    (hθR : ((shortTheta c : ℚ) : ℝ) + R < 1 / 2) : ForwardKernelLimit wt c j r K 0 := by
  have hθ : (0:ℝ) < ((shortTheta c : ℚ) : ℝ) := by exact_mod_cast shortTheta_pos hc
  refine forward_kernel_of_main rh wt hc j r K ((abs_nonneg _).trans (hK 0)) hK hR hKR hθR ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  symm
  exact mainSum_ge_three hT hθ.le _ _ (fun m hm => by
    rw [(WPD.DeltaAux.card_of_kernCoef_ne_zero (bigCoef_ne_zero hm).1).2]
    exact hr)

/-- The zero kernel. -/
theorem forward_kernel_zero (wt : BHB.Weight) (c : ℕ) (j : Fin 6) (r : ℕ) :
    ForwardKernelLimit wt c j r (fun _ => 0) 0 := by
  refine MomentLimit.congr (fun T z => ?_) MomentLimit.zero
  have h0 : WPD.kernCoef r (fun _ => (0:ℝ)) T = fun _ => 0 := by
    funext n
    unfold WPD.kernCoef
    split_ifs <;> simp
  rw [h0]
  simp [WPD.Xpoly]

#print axioms forward_kernel_of_main
#print axioms forward_kernel_one
#print axioms forward_kernel_two
#print axioms forward_kernel_ge_three
end Frontier580
end
