/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   The squarefree part of the product (mollifier) x (kernel polynomial), under RH.
   For a mollifier array `b` with `|b_k| ≤ 1 - log k / (θ log T)` on squarefree `k ≤ T^θ` and a
   kernel array `a` on squarefree `m ≤ T^R` with `|a_m| ≤ A ∏_{p | m} log p / log T`, the coprime
   part `coefSf` of the product is supported on squarefree `n ≤ T^{θ+R}` and satisfies
   `|coefSf n| ≤ M |μ(n)| (1 - log n / ((θ+R) log T))`. So it is a bounded weight times the linear
   Möbius mollifier of length `θ + R < 1/2`, and the archive's transported mixed-moment theorem
   (weighted mollifier against a kernel polynomial, here the constant `1`) gives its mean against
   `ζ′ / log T` over the zeros as the limit of the finite main term `mainSum`.
   Nothing here evaluates `mainSum`. -/
import ShortTiny
import MixedPhysicalLimit
noncomputable section
open MeasureTheory Filter Topology Distinct67 BHB
open scoped BigOperators
namespace Frontier580
set_option maxRecDepth 100000

/-- `log k / log T ≤ θ` for `k ≤ T^θ`. -/
theorem un_le_of_mem {θ T : ℝ} (hT : 1 < T) {k : ℕ} (hk : k ∈ Krange θ T) : un T k ≤ θ := by
  have hT0 : (0:ℝ) < T := by linarith
  have hk1 := BHB.Red.one_le_of_mem_Krange hk
  have hkT := BHB.Red.le_of_mem_Krange hT0.le hk
  unfold un
  rw [div_le_iff₀ (Real.log_pos hT), ← Real.log_rpow hT0]
  exact Real.log_le_log (by exact_mod_cast hk1) hkT

/-- The taper variable of the mollifier: `log (y / k) / log y = 1 - (log k / log T) / θ`. -/
theorem taper_eq {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) {k : ℕ} (hk : 1 ≤ k) :
    Real.log (ymol θ T / (k:ℝ)) / Real.log (ymol θ T) = 1 - un T k / θ := by
  have hT0 : (0:ℝ) < T := by linarith
  have hL : 0 < Real.log T := Real.log_pos hT
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  unfold ymol un
  rw [Real.log_div (Real.rpow_pos_of_pos hT0 θ).ne' hk0.ne', Real.log_rpow hT0]
  field_simp

theorem un_mul {T : ℝ} {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    un T (k * m) = un T k + un T m := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  unfold un
  rw [Nat.cast_mul, Real.log_mul hk0.ne' hm0.ne', add_div]

/-! ### Support of the squarefree part -/

theorem coefSf_eq_zero_of_not_mem {θ R T : ℝ} (hT : 1 ≤ T) (b a : ℕ → ℝ) {n : ℕ}
    (hn : n ∉ Krange (θ + R) T) : coefSf θ R T b a n = 0 := by
  unfold coefSf
  refine Finset.sum_eq_zero fun x hx => ?_
  exfalso
  obtain ⟨hmem, hxn, -⟩ := Finset.mem_filter.mp hx
  exact hn (hxn ▸ mul_mem_Krange hT (Finset.mem_product.mp hmem).1 (Finset.mem_product.mp hmem).2)

theorem coefSf_eq_zero_of_not_squarefree {θ R T : ℝ} {b a : ℕ → ℝ}
    (hb : ∀ k, b k ≠ 0 → Squarefree k) (ha : ∀ m, a m ≠ 0 → Squarefree m) {n : ℕ}
    (hn : ¬ Squarefree n) : coefSf θ R T b a n = 0 := by
  unfold coefSf
  refine Finset.sum_eq_zero fun x hx => ?_
  obtain ⟨-, hxn, hcop⟩ := Finset.mem_filter.mp hx
  by_contra h
  exact hn (hxn ▸ Nat.squarefree_mul_iff.mpr
    ⟨hcop, hb _ (left_ne_zero_of_mul h), ha _ (right_ne_zero_of_mul h)⟩)

/-- The linear Möbius mollifier on a squarefree index in range. -/
theorem abs_molCoef_X {θ T : ℝ} (hT : 1 < T) {n : ℕ} (hn : n ∈ Krange θ T) (hsq : Squarefree n) :
    |WPD.molCoef Polynomial.X θ T n| = 1 - un T n / θ := by
  have hn1 := BHB.Red.one_le_of_mem_Krange hn
  have h0 : 0 ≤ un T n := un_nonneg' hT n
  have hle : un T n ≤ θ := un_le_of_mem hT hn
  have hθ0 : 0 ≤ θ := h0.trans hle
  have hμ : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| = 1 := by
    rw [← Int.cast_abs, ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsq, Int.cast_one]
  have hnn : 0 ≤ 1 - un T n / θ := by
    rcases hθ0.eq_or_lt with h | h
    · rw [← h]; simp
    · have : un T n / θ ≤ 1 := (div_le_one h).mpr hle
      linarith
  unfold WPD.molCoef Ptilde
  rw [if_pos ⟨h0, hle⟩, Polynomial.eval_X, abs_mul, hμ, one_mul, abs_of_nonneg hnn]

/-- Pointwise bound of the squarefree part by the linear mollifier of length `θ + R`. -/
theorem abs_coefSf_le {θ R T : ℝ} (hθ : 0 < θ) (hR : 0 ≤ R) (hθR : θ + R ≤ 1) (hT : 1 < T)
    (b a : ℕ → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ k ∈ Krange θ T, |b k| ≤ 1 - un T k / θ)
    (hbsq : ∀ k, b k ≠ 0 → Squarefree k) (hasq : ∀ m, a m ≠ 0 → Squarefree m)
    (habd : ∀ m, |a m| ≤ A * ∏ p ∈ m.primeFactors, un T p) (n : ℕ) :
    |coefSf θ R T b a n| ≤
      ((θ + R) / θ * A * Real.exp 1) * |WPD.molCoef Polynomial.X (θ + R) T n| := by
  have hθR0 : 0 < θ + R := by linarith
  have hC0 : 0 ≤ (θ + R) / θ * A * Real.exp 1 := by positivity
  by_cases hn : n ∈ Krange (θ + R) T
  swap
  · rw [coefSf_eq_zero_of_not_mem hT.le b a hn, abs_zero]
    exact mul_nonneg hC0 (abs_nonneg _)
  by_cases hsq : Squarefree n
  swap
  · rw [coefSf_eq_zero_of_not_squarefree hbsq hasq hsq, abs_zero]
    exact mul_nonneg hC0 (abs_nonneg _)
  have hn1 := BHB.Red.one_le_of_mem_Krange hn
  rw [abs_molCoef_X hT hn hsq]
  have hun1 : un T n ≤ 1 := un_le_one_of_mem hT hθR hn
  have hnn : 0 ≤ 1 - un T n / (θ + R) := by
    have : un T n / (θ + R) ≤ 1 := (div_le_one hθR0).mpr (un_le_of_mem hT hn)
    linarith
  set c : ℝ := (θ + R) / θ * (1 - un T n / (θ + R)) with hc
  have hc0 : 0 ≤ c := mul_nonneg (by positivity) hnn
  have hpt : ∀ x ∈ (Krange θ T ×ˢ Krange R T).filter (fun x => x.1 * x.2 = n ∧ Nat.Coprime x.1 x.2),
      |b x.1 * a x.2| ≤ c * |a x.2| := by
    intro x hx
    obtain ⟨hmem, hxn, -⟩ := Finset.mem_filter.mp hx
    obtain ⟨hk, hm⟩ := Finset.mem_product.mp hmem
    have hk1 := BHB.Red.one_le_of_mem_Krange hk
    have hm1 := BHB.Red.one_le_of_mem_Krange hm
    have hsum : un T n = un T x.1 + un T x.2 := by rw [← hxn]; exact un_mul hk1 hm1
    have hmR : un T x.2 ≤ R := un_le_of_mem hT hm
    have hbk : |b x.1| ≤ c := by
      refine (hb x.1 hk).trans ?_
      have e : c = 1 - (un T n - R) / θ := by rw [hc]; field_simp; ring
      rw [e]
      have : (un T n - R) / θ ≤ un T x.1 / θ :=
        div_le_div_of_nonneg_right (by linarith) hθ.le
      linarith
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hbk (abs_nonneg _)
  calc |coefSf θ R T b a n|
      ≤ ∑ x ∈ (Krange θ T ×ˢ Krange R T).filter (fun x => x.1 * x.2 = n ∧ Nat.Coprime x.1 x.2),
          |b x.1 * a x.2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ (Krange θ T ×ˢ Krange R T).filter (fun x => x.1 * x.2 = n ∧ Nat.Coprime x.1 x.2),
          c * |a x.2| := Finset.sum_le_sum hpt
    _ ≤ ∑ x ∈ (Krange θ T ×ˢ Krange R T).filter (fun x => x.1 * x.2 = n), c * |a x.2| := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, hx.2.1⟩
        · intro x _ _; exact mul_nonneg hc0 (abs_nonneg _)
    _ = c * ∑ x ∈ (Krange θ T ×ˢ Krange R T).filter (fun x => x.1 * x.2 = n), |a x.2| := by
        rw [Finset.mul_sum]
    _ ≤ c * ∑ m ∈ n.divisors, |a m| :=
        mul_le_mul_of_nonneg_left
          (fiber_sum_le (by omega) (fun m => |a m|) (fun m => abs_nonneg _)) hc0
    _ ≤ c * (A * Real.exp (un T n)) :=
        mul_le_mul_of_nonneg_left (sum_divisors_abs_le hT hn1 a hA hasq habd) hc0
    _ ≤ c * (A * Real.exp 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hun1) hA) hc0
    _ = (θ + R) / θ * A * Real.exp 1 * (1 - un T n / (θ + R)) := by rw [hc]; ring

/-! ### The weight family -/

/-- Ratio of the squarefree part to `M` times the linear mollifier of length `θ + R`. -/
def sfRatio (θ R M : ℝ) (b a : ℝ → ℕ → ℝ) (T : ℝ) (k : ℕ) : ℝ :=
  coefSf θ R T (b T) (a T) k / (M * WPD.molCoef Polynomial.X (θ + R) T k)

/-- The squarefree part as a bounded weight on the linear Möbius mollifier. The weight is a
function of `L = log T`; the clamp makes it bounded for every argument. -/
def sfFamily (θ R M : ℝ) (b a : ℝ → ℕ → ℝ) : FortyBoxMixed.Family where
  w L k := if |sfRatio θ R M b a (Real.exp L) k| ≤ 1 then sfRatio θ R M b a (Real.exp L) k else 0
  bounded := by
    intro L k
    split_ifs with h
    · exact h
    · norm_num

theorem sfFamily_w (θ R M : ℝ) (b a : ℝ → ℕ → ℝ) {T : ℝ} (hT : 0 < T) (k : ℕ) :
    (sfFamily θ R M b a).w (Real.log T) k =
      if |sfRatio θ R M b a T k| ≤ 1 then sfRatio θ R M b a T k else 0 := by
  change (if |sfRatio θ R M b a (Real.exp (Real.log T)) k| ≤ 1 then
    sfRatio θ R M b a (Real.exp (Real.log T)) k else 0) = _
  rw [Real.exp_log hT]

/-- The squarefree part is `M` times the weighted linear mollifier. -/
theorem coefSf_eq_weighted {θ R T M : ℝ} (hT : 0 < T) (b a : ℝ → ℕ → ℝ) (hM : 0 < M) (n : ℕ)
    (hbd : |coefSf θ R T (b T) (a T) n| ≤ M * |WPD.molCoef Polynomial.X (θ + R) T n|) :
    coefSf θ R T (b T) (a T) n =
      M * (WPD.molCoef Polynomial.X (θ + R) T n * (sfFamily θ R M b a).w (Real.log T) n) := by
  rw [sfFamily_w θ R M b a hT n]
  by_cases h0 : WPD.molCoef Polynomial.X (θ + R) T n = 0
  · rw [h0, abs_zero, mul_zero] at hbd
    rw [h0, zero_mul, mul_zero]
    exact abs_nonpos_iff.mp hbd
  · have hx : |sfRatio θ R M b a T n| ≤ 1 := by
      unfold sfRatio
      rw [abs_div, abs_mul, abs_of_pos hM]
      exact (div_le_one (mul_pos hM (abs_pos.mpr h0))).mpr hbd
    rw [if_pos hx]
    unfold sfRatio
    field_simp

/-! ### The main term and the limit -/

/-- The finite main term of the squarefree part: the Ramanujan main term against the constant
polynomial `1`. -/
def mainSum (θ R T : ℝ) (b a : ℕ → ℝ) : ℝ :=
  (Real.log T)⁻¹ ^ 2 * ∑ k ∈ Krange (θ + R) T, coefSf θ R T b a k * WPD.ckn T k 1

theorem Xpoly_one (T : ℝ) (z : ℂ) :
    WPD.Xpoly (WPD.kernCoef 0 (fun _ => (1:ℝ)) T) z = 1 := by
  rw [WPD.XuAux.Xpoly_eq_sum (S := {1}) (fun n hn => by
    rw [WPD.DeltaAux.kernCoef_zero_eq] at hn
    split_ifs at hn with h
    · simp [h]
    · exact absurd rfl hn)]
  simp [WPD.DeltaAux.kernCoef_zero_eq]

/-- The mean of the squarefree part against `ζ′ / log T` over the zeros is the limit of its
finite main term. -/
theorem squarefree_limit (rh : RiemannHypothesis) (w : BHB.Weight) {θ R : ℝ} (hθ : 0 < θ)
    (hR : 0 ≤ R) (hθR : θ + R < 1 / 2) (b a : ℝ → ℕ → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ᶠ T : ℝ in atTop, ∀ k ∈ Krange θ T, |b T k| ≤ 1 - un T k / θ)
    (hbsq : ∀ᶠ T : ℝ in atTop, ∀ k, b T k ≠ 0 → Squarefree k)
    (hasq : ∀ᶠ T : ℝ in atTop, ∀ m, a T m ≠ 0 → Squarefree m)
    (habd : ∀ᶠ T : ℝ in atTop, ∀ m, |a T m| ≤ A * ∏ p ∈ m.primeFactors, un T p)
    {c : ℝ} (hc : Tendsto (fun T => mainSum θ R T (b T) (a T)) atTop (𝓝 c)) :
    MomentLimit w.toHeightWeight (fun T z => (deriv riemannZeta z *
      (∑ n ∈ Krange (θ + R) T, ((coefSf θ R T (b T) (a T) n : ℝ) : ℂ) * (n : ℂ) ^ (-z)) /
        (Real.log T : ℂ)).re) c := by
  have hθR0 : 0 < θ + R := by linarith
  set M : ℝ := (θ + R) / θ * A * Real.exp 1 + 1 with hM
  have hM0 : 0 < M := by positivity
  set g := sfFamily θ R M b a with hg
  -- the squarefree part as a weighted mollifier, eventually
  have key : ∀ᶠ T : ℝ in atTop, ∀ n, coefSf θ R T (b T) (a T) n =
      M * (WPD.molCoef Polynomial.X (θ + R) T n * g.w (Real.log T) n) := by
    filter_upwards [hb, hbsq, hasq, habd, eventually_gt_atTop (1:ℝ)] with T hbT hbsqT hasqT habdT hT n
    refine coefSf_eq_weighted (by linarith) b a hM0 n ?_
    refine (abs_coefSf_le hθ hR (by linarith) hT (b T) (a T) hA hbT hbsqT hasqT habdT n).trans ?_
    exact mul_le_mul_of_nonneg_right (by rw [hM]; linarith) (abs_nonneg _)
  -- the main term of the transported theorem
  have hMM : ∀ᶠ T : ℝ in atTop,
      mainSum θ R T (b T) (a T) / M =
        WPD.MM T (FortyBoxMixed.Distinct67.WPD.molCoef g Polynomial.X (θ + R) T)
          (WPD.kernCoef 0 (fun _ => (1:ℝ)) T) := by
    filter_upwards [key, eventually_gt_atTop (1:ℝ)] with T hkey hT
    have hx : ∀ k, FortyBoxMixed.Distinct67.WPD.molCoef g Polynomial.X (θ + R) T k =
        coefSf θ R T (b T) (a T) k / M := by
      intro k
      change WPD.molCoef Polynomial.X (θ + R) T k * g.w (Real.log T) k = _
      rw [hkey k]; field_simp
    have hin : ∀ k, ∑' n : ℕ, FortyBoxMixed.Distinct67.WPD.molCoef g Polynomial.X (θ + R) T k *
        WPD.kernCoef 0 (fun _ => (1:ℝ)) T n / n * WPD.ckn T k n =
        coefSf θ R T (b T) (a T) k / M * WPD.ckn T k 1 := by
      intro k
      rw [tsum_eq_single 1 (fun n hn => by
        rw [WPD.DeltaAux.kernCoef_zero_eq, if_neg hn]; simp)]
      rw [WPD.DeltaAux.kernCoef_zero_eq, if_pos rfl, hx k]
      simp
    unfold WPD.MM mainSum
    simp_rw [hin]
    rw [tsum_eq_sum (s := Krange (θ + R) T) (fun k hk => by
      rw [coefSf_eq_zero_of_not_mem hT.le (b T) (a T) hk]; simp)]
    rw [mul_div_assoc, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have hlim : Tendsto (fun T => WPD.MM T (FortyBoxMixed.Distinct67.WPD.molCoef g Polynomial.X (θ + R) T)
      (WPD.kernCoef 0 (fun _ => (1:ℝ)) T)) atTop (𝓝 (c / M)) :=
    (hc.div_const M).congr' hMM
  have hcond : ∀ᶠ T : ℝ in atTop,
      WPD.CondN (1 / 2) 0 |(fun _ : Fin 0 → ℝ => (1:ℝ)) 0| T (WPD.kernCoef 0 (fun _ => (1:ℝ)) T) := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    exact WPD.DeltaAux.condN_const (fun _ => (1:ℝ)) (by norm_num) hT
  have h0 := FortyBoxMixed.Distinct67.WPD.XuAux.momentLimit_of_condN g rh w Polynomial.X
    (by simp) hθR0 hθR (by norm_num : (0:ℝ) < 1 / 2) (by norm_num : (1:ℝ) / 2 < 1) 0 _ _ hcond hlim
  have h1 := h0.const_mul M
  rw [mul_div_cancel₀ c hM0.ne'] at h1
  refine WPD.DeltaAux.momentLimit_congr_ev ?_ h1
  filter_upwards [key, eventually_gt_atTop (1:ℝ)] with T hkey hT z
  have hMc : (M:ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
  have hT0 : (0:ℝ) < T := by linarith
  have es : (∑ n ∈ Krange (θ + R) T, ((coefSf θ R T (b T) (a T) n : ℝ) : ℂ) * (n : ℂ) ^ (-z)) =
      (M:ℂ) * FortyBoxMixed.Distinct67.Bmol g Polynomial.X (θ + R) T z := by
    unfold FortyBoxMixed.Distinct67.Bmol FortyBoxMixed.LowBand.BmolP
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 := BHB.Red.one_le_of_mem_Krange hn
    have hbc : FortyBoxMixed.LowBand.bcoefP g (fun x => Polynomial.eval x Polynomial.X) (θ + R) T n =
        WPD.molCoef Polynomial.X (θ + R) T n * g.w (Real.log T) n := by
      change LowBand.bcoefP (fun x => Polynomial.eval x Polynomial.X) (θ + R) T n *
        g.w (Real.log T) n = _
      congr 1
      unfold LowBand.bcoefP WPD.molCoef Ptilde
      rw [if_pos ⟨un_nonneg' hT n, un_le_of_mem hT hn⟩]
      simp only [Polynomial.eval_X]
      rw [taper_eq hθR0 hT hn1]
    rw [hbc, hkey n]
    push_cast
    ring
  rw [Xpoly_one, star_one, mul_one, es, ← Complex.re_ofReal_mul]
  congr 1
  unfold FortyBoxMixed.Distinct67.detector
  ring

#print axioms abs_coefSf_le
#print axioms squarefree_limit
end Frontier580
end
