/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   The mean of `Re (d · conj P_a · P_b)` over the zeros, under RH: short detector `d` of grade
   `c ≤ 4`, `P_a` and `P_b` the prime polynomials of the channels `a` (cost at most `10 - c`) and
   `b` (cost at most `c`). The limit is `tripleValue`.
   Steps: the primes of `P_b` below `T^δ(T)`, `δ = cutExp2`, are removed by Cauchy-Schwarz against
   `d`: the product `P_a · P_b(tiny)` is a Dirichlet polynomial on integers with exactly two
   prime factors and coefficients `O(δ)`, so it has mean square zero (`triple_tiny_zero`). The
   product of the mollifier with the rest splits into the coprime part, whose mean against
   `conj P_a` is the public main term (`squarefree_mixed_limit`, `tripleMM_tendsto`), and the
   collision part, which has mean square zero (`collision_sq_zero`). -/
import ShortCollisionSq
noncomputable section
open MeasureTheory Filter Topology Distinct67 Polynomial FortyBoxMarked FortyBoxMarked.Mixed
open FrontierWords
open BHB (Krange ymol)
open scoped BigOperators
namespace Frontier580
open FrontierCubature
set_option maxRecDepth 100000

theorem re_mul_star_comm (x y : ℂ) : (x * star y).re = (y * star x).re := by
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-! ### The small-prime part inside the triple -/

/-- Every coefficient of the small-prime part of a kernel polynomial is at most `A |δ|`. -/
theorem abs_tiny_le {r : ℕ} {K : (Fin r → ℝ) → ℝ} {A s δ T : ℝ} (hA : 0 ≤ A)
    (hK : ∀ u, |K u| ≤ A) (hT : 1 < T) (hs : s ≤ 1) (hKs : ∀ u, K u ≠ 0 → ∑ i, u i ≤ s) (n : ℕ) :
    |tinyCoef (T ^ δ) (WPD.kernCoef r K T) n| ≤ A * |δ| := by
  have hL : 0 < Real.log T := Real.log_pos hT
  have hT0 : (0:ℝ) < T := by linarith
  by_cases h0 : tinyCoef (T ^ δ) (WPD.kernCoef r K T) n = 0
  · rw [h0, abs_zero]; exact mul_nonneg hA (abs_nonneg _)
  · obtain ⟨hk, p, hp, hpY⟩ := tinyCoef_ne_zero h0
    have hmem : n ∈ Krange s T := WPD.XuAux.kernCoef_mem_Icc hKs hT hk
    have hn1 : 1 ≤ n := BHB.Red.one_le_of_mem_Krange hmem
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp0 : (0:ℝ) < p := by exact_mod_cast hpp.pos
    have hup : un T p ≤ δ := by
      unfold un
      rw [div_le_iff₀ hL, ← Real.log_rpow hT0]
      exact Real.log_le_log hp0 hpY.le
    have hup0 : 0 ≤ un T p := un_nonneg' hT p
    have hun1 : un T n ≤ 1 := un_le_one_of_mem hT hs hmem
    have hle1 : ∀ q ∈ n.primeFactors, un T q ≤ 1 := by
      intro q hq
      have hqn : q ≤ n := Nat.le_of_dvd hn1 (Nat.dvd_of_mem_primeFactors hq)
      have hq0 : (0:ℝ) < q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos
      have h2 : un T q ≤ un T n := by
        unfold un
        exact div_le_div_of_nonneg_right (Real.log_le_log hq0 (by exact_mod_cast hqn)) hL.le
      linarith
    have hprod : ∏ q ∈ n.primeFactors, un T q ≤ δ := by
      rw [← Finset.mul_prod_erase _ _ hp]
      calc un T p * ∏ q ∈ n.primeFactors.erase p, un T q ≤ δ * 1 :=
            mul_le_mul hup
              (Finset.prod_le_one₀ (fun q _ => un_nonneg' hT q)
                (fun q hq => hle1 q (Finset.mem_of_mem_erase hq)))
              (Finset.prod_nonneg fun q _ => un_nonneg' hT q) (hup0.trans hup)
        _ = δ := mul_one δ
    calc |tinyCoef (T ^ δ) (WPD.kernCoef r K T) n| ≤ |WPD.kernCoef r K T n| := abs_tinyCoef_le _ _ n
      _ ≤ A * ∏ q ∈ n.primeFactors, un T q := WPD.DeltaAux.abs_kernCoef_le hA hK hT n
      _ ≤ A * δ := mul_le_mul_of_nonneg_left hprod hA
      _ ≤ A * |δ| := mul_le_mul_of_nonneg_left (le_abs_self δ) hA

/-- The coefficients of the full product vanish outside the product range. -/
theorem conv_eq_zero_of_not_mem {θ R T : ℝ} (hT : 1 ≤ T) (b a : ℕ → ℝ) {n : ℕ}
    (hn : n ∉ Krange (θ + R) T) : coefSf θ R T b a n + coefCol θ R T b a n = 0 := by
  rw [coef_add]
  refine Finset.sum_eq_zero fun x hx => ?_
  exfalso
  obtain ⟨hmem, hxn⟩ := Finset.mem_filter.mp hx
  exact hn (hxn ▸ mul_mem_Krange hT (Finset.mem_product.mp hmem).1 (Finset.mem_product.mp hmem).2)

/-- A product of two arrays on the primes lives on integers with exactly two prime factors. -/
theorem conv_cardFactors {θ R T : ℝ} {b a : ℕ → ℝ} (hb : ∀ k, b k ≠ 0 → k.Prime)
    (ha : ∀ m, a m ≠ 0 → m.Prime) {n : ℕ}
    (hn : coefSf θ R T b a n + coefCol θ R T b a n ≠ 0) :
    ArithmeticFunction.cardFactors n = 2 := by
  rw [coef_add] at hn
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hp := hb _ (left_ne_zero_of_mul hne)
  have hq := ha _ (right_ne_zero_of_mul hne)
  rw [← (Finset.mem_filter.mp hx).2, ArithmeticFunction.cardFactors_mul hp.ne_zero hq.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hp, ArithmeticFunction.cardFactors_apply_prime hq]

/-- The von Mangoldt off-diagonal vanishes for coefficients on integers with a fixed number of
prime factors counted with multiplicity. -/
theorem sigma2_cardFactors_zero {g : ℕ → ℝ} {r : ℕ} (hr : 0 < r)
    (h : ∀ n, g n ≠ 0 → ArithmeticFunction.cardFactors n = r) (X : ℕ) : sigma2 g g X = 0 := by
  have key : ∀ l n : ℕ, 2 ≤ l → g (l * n) * g n = 0 := by
    intro l n hl
    by_contra hne
    have h1 := h _ (left_ne_zero_of_mul hne)
    have h2 := h _ (right_ne_zero_of_mul hne)
    have hn0 : n ≠ 0 := by
      intro h0
      rw [h0, ArithmeticFunction.cardFactors_zero] at h2
      omega
    rw [ArithmeticFunction.cardFactors_mul (by omega) hn0, h2] at h1
    have hl0 : 0 < ArithmeticFunction.cardFactors l := by
      rw [ArithmeticFunction.cardFactors_apply]
      refine List.length_pos_of_ne_nil ?_
      rw [Ne, Nat.primeFactorsList_eq_nil]
      omega
    omega
  unfold sigma2
  refine Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun n _ => ?_
  have h0 := key l n (Finset.mem_Icc.mp hl).1
  rw [mul_comm (g n) (g (l * n)), h0]
  simp

/-- Zero mean of `Re (f · conj P_w · P_v(tiny))` for a field `f` with a Gram limit. -/
theorem triple_tiny_zero (rh : RiemannHypothesis) (w : TMA.HeightWeight) {f : ℝ → ℂ → ℂ} {G : ℝ}
    (hf : MomentLimit w (fun T z => (f T z * star (f T z)).re) G)
    {Kv Kw : (Fin 1 → ℝ) → ℝ} {Av Aw R h : ℝ} (hAv : 0 ≤ Av) (hAw : 0 ≤ Aw)
    (hKv : ∀ u, |Kv u| ≤ Av) (hKw : ∀ u, |Kw u| ≤ Aw) (hR : 0 < R) (hh : 0 < h)
    (hRh : R + h < 1) (hKvR : ∀ u, Kv u ≠ 0 → ∑ i, u i ≤ R)
    (hKwh : ∀ u, Kw u ≠ 0 → ∑ i, u i ≤ h) (δ : ℝ → ℝ)
    (hδ : Tendsto (fun T : ℝ => δ T ^ 2 * (1 + Real.log T)) atTop (𝓝 0)) :
    MomentLimit w (fun T z => (f T z * star (WPD.Xpoly (WPD.kernCoef 1 Kw T) z) *
      WPD.Xpoly (tinyCoef (T ^ δ T) (WPD.kernCoef 1 Kv T)) z).re) 0 := by
  let t : ℝ → ℕ → ℝ := fun T => tinyCoef (T ^ δ T) (WPD.kernCoef 1 Kv T)
  let a : ℝ → ℕ → ℝ := fun T => WPD.kernCoef 1 Kw T
  let g : ℝ → ℕ → ℝ := fun T n => coefSf R h T (t T) (a T) n + coefCol R h T (t T) (a T) n
  have htp : ∀ T k, t T k ≠ 0 → k.Prime := fun T k hk => by
    obtain ⟨hsq, hc⟩ := WPD.DeltaAux.card_of_kernCoef_ne_zero (tinyCoef_ne_zero hk).1
    exact prime_of_card_one hsq hc
  have hap : ∀ T m, a T m ≠ 0 → m.Prime := fun T m hm => by
    obtain ⟨hsq, hc⟩ := WPD.DeltaAux.card_of_kernCoef_ne_zero hm
    exact prime_of_card_one hsq hc
  have hsupp : ∀ᶠ T : ℝ in atTop, ∀ n, g T n ≠ 0 → 1 ≤ n ∧ (n:ℝ) ≤ T ^ (R + h) := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT n hn
    have hmem : n ∈ Krange (R + h) T := by
      by_contra hnm
      exact hn (conv_eq_zero_of_not_mem hT.le (t T) (a T) hnm)
    exact ⟨BHB.Red.one_le_of_mem_Krange hmem, BHB.Red.le_of_mem_Krange (by linarith) hmem⟩
  have hoff : ∀ᶠ T : ℝ in atTop, sigma2 (g T) (g T) ⌊T ^ (R + h)⌋₊ = 0 :=
    Eventually.of_forall fun T => sigma2_cardFactors_zero (by norm_num)
      (fun n hn => conv_cardFactors (htp T) (hap T) hn) _
  set C : ℝ := Av * (Aw * Real.exp 1) with hC
  have hC0 : 0 ≤ C := by positivity
  have hen : Tendsto (fun T : ℝ => ∑ n ∈ Finset.Icc 1 ⌊T ^ (R + h)⌋₊, g T n ^ 2 / (n:ℝ)) atTop
      (𝓝 0) := by
    have hlim : Tendsto (fun T : ℝ => C ^ 2 * (δ T ^ 2 * (1 + Real.log T))) atTop (𝓝 0) := by
      simpa using hδ.const_mul (C ^ 2)
    refine squeeze_zero' ?_ ?_ hlim
    · exact Eventually.of_forall fun T => Finset.sum_nonneg fun n _ =>
        div_nonneg (sq_nonneg _) (Nat.cast_nonneg n)
    · filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
      have hpt : ∀ n ∈ Finset.Icc 1 ⌊T ^ (R + h)⌋₊, g T n ^ 2 / (n:ℝ) ≤
          C ^ 2 * δ T ^ 2 * (1 / (n:ℝ)) := by
        intro n hn
        have hnK : n ∈ Krange (R + h) T := hn
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
        have hun : un T n ≤ 1 := un_le_one_of_mem hT hRh.le hnK
        have habs : |g T n| ≤ C * |δ T| := by
          change |coefSf R h T (t T) (a T) n + coefCol R h T (t T) (a T) n| ≤ _
          rw [coef_add]
          calc |∑ x ∈ (Krange R T ×ˢ Krange h T).filter (fun x => x.1 * x.2 = n),
                t T x.1 * a T x.2|
              ≤ ∑ x ∈ (Krange R T ×ˢ Krange h T).filter (fun x => x.1 * x.2 = n),
                  (Av * |δ T|) * |a T x.2| := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_right
                  (abs_tiny_le hAv hKv hT (by linarith) hKvR x.1) (abs_nonneg _)
            _ = (Av * |δ T|) *
                  ∑ x ∈ (Krange R T ×ˢ Krange h T).filter (fun x => x.1 * x.2 = n),
                    |a T x.2| := by rw [Finset.mul_sum]
            _ ≤ (Av * |δ T|) * ∑ m ∈ n.divisors, |a T m| :=
                mul_le_mul_of_nonneg_left
                  (fiber_sum_le (by omega) (fun m => |a T m|) (fun m => abs_nonneg _))
                  (mul_nonneg hAv (abs_nonneg _))
            _ ≤ (Av * |δ T|) * (Aw * Real.exp (un T n)) :=
                mul_le_mul_of_nonneg_left
                  (sum_divisors_abs_le hT hn1 (a T) hAw
                    (fun m hm => (WPD.DeltaAux.card_of_kernCoef_ne_zero hm).1)
                    (fun m => WPD.DeltaAux.abs_kernCoef_le hAw hKw hT m))
                  (mul_nonneg hAv (abs_nonneg _))
            _ ≤ (Av * |δ T|) * (Aw * Real.exp 1) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hun) hAw)
                  (mul_nonneg hAv (abs_nonneg _))
            _ = C * |δ T| := by rw [hC]; ring
        rw [div_eq_mul_one_div]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc g T n ^ 2 = |g T n| ^ 2 := (sq_abs _).symm
          _ ≤ (C * |δ T|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = C ^ 2 * δ T ^ 2 := by rw [mul_pow, sq_abs]
      calc ∑ n ∈ Finset.Icc 1 ⌊T ^ (R + h)⌋₊, g T n ^ 2 / (n:ℝ)
          ≤ ∑ n ∈ Finset.Icc 1 ⌊T ^ (R + h)⌋₊, C ^ 2 * δ T ^ 2 * (1 / (n:ℝ)) :=
            Finset.sum_le_sum hpt
        _ = C ^ 2 * δ T ^ 2 * ∑ n ∈ Finset.Icc 1 ⌊T ^ (R + h)⌋₊, 1 / (n:ℝ) := by
            rw [Finset.mul_sum]
        _ ≤ C ^ 2 * δ T ^ 2 * (1 + Real.log T) :=
            mul_le_mul_of_nonneg_left (sum_inv_le hT.le hRh.le) (by positivity)
        _ = C ^ 2 * (δ T ^ 2 * (1 + Real.log T)) := by ring
  have hsq0 := small_energy_zero rh w (by linarith : 0 < R + h) hRh g hsupp hoff hen
  -- the product polynomial
  have hg2 : MomentLimit w (fun T z =>
      ((WPD.Xpoly (WPD.kernCoef 1 Kw T) z *
          star (WPD.Xpoly (tinyCoef (T ^ δ T) (WPD.kernCoef 1 Kv T)) z)) *
        star (WPD.Xpoly (WPD.kernCoef 1 Kw T) z *
          star (WPD.Xpoly (tinyCoef (T ^ δ T) (WPD.kernCoef 1 Kv T)) z))).re) 0 := by
    refine WPD.DeltaAux.momentLimit_congr_ev ?_ hsq0
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT z
    have hXt : WPD.Xpoly (tinyCoef (T ^ δ T) (WPD.kernCoef 1 Kv T)) z =
        ∑ k ∈ Krange R T, ((t T k : ℝ) : ℂ) * (k : ℂ) ^ (-z) :=
      WPD.XuAux.Xpoly_eq_sum (fun n hn =>
        WPD.XuAux.kernCoef_mem_Icc hKvR hT (tinyCoef_ne_zero hn).1) z
    have hXa : WPD.Xpoly (WPD.kernCoef 1 Kw T) z =
        ∑ m ∈ Krange h T, ((a T m : ℝ) : ℂ) * (m : ℂ) ^ (-z) :=
      WPD.XuAux.Xpoly_eq_sum (fun n hn => WPD.XuAux.kernCoef_mem_Icc hKwh hT hn) z
    have hps := product_split (θ := R) (R := h) hT.le (t T) (a T) z
    have hsum : (∑ n ∈ Finset.Icc 1 ⌊T ^ (R + h)⌋₊, ((g T n : ℝ) : ℂ) * (n : ℂ) ^ (-z)) =
        WPD.Xpoly (tinyCoef (T ^ δ T) (WPD.kernCoef 1 Kv T)) z *
          WPD.Xpoly (WPD.kernCoef 1 Kw T) z := by
      rw [hXt, hXa, hps, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      change ((coefSf R h T (t T) (a T) n + coefCol R h T (t T) (a T) n : ℝ) : ℂ) * _ = _
      push_cast
      ring
    rw [hsum, WPD.DeltaAux.re_mul_star_self, norm_mul, norm_mul, norm_star, mul_comm]
  exact MomentLimit.congr (fun T z => by simp only [star_mul', star_star]; ring_nf)
    (WPD.DeltaAux.cross_zero w hf hg2)

#print axioms abs_tiny_le
#print axioms sigma2_cardFactors_zero
#print axioms triple_tiny_zero
end Frontier580
end
