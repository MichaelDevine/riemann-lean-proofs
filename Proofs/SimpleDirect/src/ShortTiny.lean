/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Removal of the small primes of a kernel polynomial, under RH.
   A coefficient array is split at a threshold `Y`: `bigCoef` keeps the integers all of whose
   primes are at least `Y`, `tinyCoef` the others. For the squarefree kernel polynomial of a
   bounded kernel in `r` prime variables and the threshold `Y = T^δ(T)` with
   `δ(T)² (1 + log T) → 0`, the small-prime part has mean square zero over the zeros: the public
   mean value theorem over the zeros (`mean_value_a`) applies to any real coefficients, its von
   Mangoldt off-diagonal vanishes for coefficients supported on squarefree integers with exactly
   `r` primes, and the diagonal energy is at most `A² δ² (1 + log T)`. By Cauchy-Schwarz
   (`cross_zero`) its mean against any field with a Gram limit is zero. -/
import ShortProduct
noncomputable section
open MeasureTheory Filter Topology Distinct67 BHB
open scoped BigOperators
namespace Frontier580
set_option maxRecDepth 100000

/-- The part of a coefficient array on the integers all of whose prime factors are at least `Y`. -/
def bigCoef (Y : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  if ∀ p ∈ n.primeFactors, Y ≤ (p:ℝ) then a n else 0

/-- The part of a coefficient array on the integers with a prime factor below `Y`. -/
def tinyCoef (Y : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  if ∀ p ∈ n.primeFactors, Y ≤ (p:ℝ) then 0 else a n

theorem big_add_tiny (Y : ℝ) (a : ℕ → ℝ) (n : ℕ) : bigCoef Y a n + tinyCoef Y a n = a n := by
  unfold bigCoef tinyCoef; split_ifs <;> simp

theorem bigCoef_ne_zero {Y : ℝ} {a : ℕ → ℝ} {n : ℕ} (h : bigCoef Y a n ≠ 0) :
    a n ≠ 0 ∧ ∀ p ∈ n.primeFactors, Y ≤ (p:ℝ) := by
  unfold bigCoef at h
  split_ifs at h with h1
  · exact ⟨h, h1⟩
  · exact absurd rfl h

theorem tinyCoef_ne_zero {Y : ℝ} {a : ℕ → ℝ} {n : ℕ} (h : tinyCoef Y a n ≠ 0) :
    a n ≠ 0 ∧ ∃ p ∈ n.primeFactors, (p:ℝ) < Y := by
  unfold tinyCoef at h
  split_ifs at h with h1
  · exact absurd rfl h
  · exact ⟨h, by simpa only [not_forall, not_le, exists_prop] using h1⟩

theorem abs_bigCoef_le (Y : ℝ) (a : ℕ → ℝ) (n : ℕ) : |bigCoef Y a n| ≤ |a n| := by
  unfold bigCoef; split_ifs <;> simp

theorem abs_tinyCoef_le (Y : ℝ) (a : ℕ → ℝ) (n : ℕ) : |tinyCoef Y a n| ≤ |a n| := by
  unfold tinyCoef; split_ifs <;> simp

/-! ### Mean square of a polynomial with small energy -/

/-- Coefficients supported on squarefree integers with exactly `r` primes never have
`a (l n) a n ≠ 0` for `l ≥ 2`. -/
theorem mul_eq_zero_of_card {a : ℕ → ℝ} {r : ℕ}
    (h : ∀ n, a n ≠ 0 → Squarefree n ∧ n.primeFactors.card = r) {l n : ℕ} (hl : 2 ≤ l) :
    a (l * n) * a n = 0 := by
  by_contra hne
  have h1 : a (l * n) ≠ 0 := left_ne_zero_of_mul hne
  have h2 : a n ≠ 0 := right_ne_zero_of_mul hne
  obtain ⟨hsq, hc⟩ := h _ h1
  obtain ⟨-, hc'⟩ := h _ h2
  have hcop : Nat.Coprime l n := (Nat.squarefree_mul_iff.mp hsq).1
  have hcard : (l * n).primeFactors.card = l.primeFactors.card + n.primeFactors.card := by
    rw [hcop.primeFactors_mul, Finset.card_union_of_disjoint hcop.disjoint_primeFactors]
  have hl1 : 0 < l.primeFactors.card := by
    rw [Finset.card_pos]
    exact Nat.nonempty_primeFactors.mpr (by omega)
  omega

/-- The von Mangoldt off-diagonal of the mean value over the zeros vanishes for such
coefficients. -/
theorem sigma2_self_zero {a : ℕ → ℝ} {r : ℕ}
    (h : ∀ n, a n ≠ 0 → Squarefree n ∧ n.primeFactors.card = r) (X : ℕ) : sigma2 a a X = 0 := by
  unfold sigma2
  refine Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun n _ => ?_
  have h0 := mul_eq_zero_of_card h (l := l) (n := n) (Finset.mem_Icc.mp hl).1
  rw [mul_comm (a n) (a (l * n)), h0]
  simp

/-- A Dirichlet polynomial of length below one, with no von Mangoldt off-diagonal and with
energy `∑ a_n² / n` tending to zero, has mean square zero over the zeros. -/
theorem small_energy_zero (rh : RiemannHypothesis) (w : TMA.HeightWeight) {s : ℝ} (hs : 0 < s)
    (hs' : s < 1) (a : ℝ → ℕ → ℝ)
    (hsupp : ∀ᶠ T : ℝ in atTop, ∀ n, a T n ≠ 0 → 1 ≤ n ∧ (n:ℝ) ≤ T ^ s)
    (hoff : ∀ᶠ T : ℝ in atTop, sigma2 (a T) (a T) ⌊T ^ s⌋₊ = 0)
    (hen : Tendsto (fun T : ℝ => ∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, a T n ^ 2 / (n:ℝ)) atTop (𝓝 0)) :
    MomentLimit w (fun T z =>
      ‖∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, ((a T n : ℝ) : ℂ) * (n : ℂ) ^ (-z)‖ ^ 2) 0 := by
  obtain ⟨D, hD, h⟩ := mean_value_a rh w hs hs'
  intro ε hε
  have hπ : 0 < Real.pi := Real.pi_pos
  set c : ℝ := |w.kap1| + 4 * Real.pi * D + 1 with hc
  have hc0 : 0 < c := by positivity
  have hsmall := (Metric.tendsto_nhds.mp hen) (ε / c) (div_pos hε hc0)
  filter_upwards [h, hsupp, hoff, hsmall, eventually_ge_atTop (8 : ℝ)] with T hT hsT hoT hE hT8
  obtain ⟨v, hv, hb⟩ := hT (a T) (a T) hsT hsT
  refine ⟨v, ?_, ?_⟩
  · refine hv.congr_fun fun z => ?_
    rw [WPD.DeltaAux.re_mul_star_self]
  · rw [mul_zero, zero_mul, sub_zero]
    set E := ∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, a T n ^ 2 / (n:ℝ) with hEdef
    have hE0 : 0 ≤ E :=
      Finset.sum_nonneg fun n _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg n)
    have hE' : E ≤ ε / c := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hE0] at hE
      exact hE.le
    have hs1 : sigma1 (a T) (a T) ⌊T ^ s⌋₊ = E := by
      unfold sigma1
      exact Finset.sum_congr rfl fun n _ => by rw [pow_two]
    have hen2 : ∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, (a T n ^ 2 + a T n ^ 2) / (n:ℝ) = 2 * E := by
      rw [hEdef, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [hs1, hoT, sub_zero, hen2] at hb
    have hT0 : (0:ℝ) < T := by linarith
    have hL1 : 1 ≤ Real.log T :=
      (Real.le_log_iff_exp_le hT0).mpr ((Real.exp_one_lt_d9.trans (by norm_num)).le.trans hT8)
    have h2π : 2 * Real.pi ≤ T := by linarith [Real.pi_le_four]
    have hlog0 : 0 ≤ Real.log (T / (2 * Real.pi)) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr h2π)
    have hlog : Real.log (T / (2 * Real.pi)) ≤ Real.log T :=
      Real.log_le_log (by positivity) (div_le_self hT0.le (by linarith [Real.pi_gt_three]))
    have hD0 : 0 ≤ TMA.Dsc T := dsc_nonneg_of_one_le (by linarith)
    set X := w.kap1 * (T / (2 * Real.pi)) * (Real.log (T / (2 * Real.pi)) * E) with hX
    have hXle : |X| ≤ |w.kap1| * E * TMA.Dsc T := by
      rw [hX, abs_mul, abs_mul, abs_mul, abs_of_nonneg hlog0, abs_of_nonneg hE0,
        abs_of_nonneg (by positivity : 0 ≤ T / (2 * Real.pi))]
      unfold TMA.Dsc
      calc |w.kap1| * (T / (2 * Real.pi)) * (Real.log (T / (2 * Real.pi)) * E)
          ≤ |w.kap1| * (T / (2 * Real.pi)) * (Real.log T * E) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog hE0) (by positivity)
        _ = |w.kap1| * E * (T * Real.log T / (2 * Real.pi)) := by ring
    have hDle : D * T * (2 * E) ≤ 4 * Real.pi * D * E * TMA.Dsc T := by
      unfold TMA.Dsc
      have h1 : D * T * (2 * E) = 4 * Real.pi * D * E * (T * 1 / (2 * Real.pi)) := by
        field_simp; ring
      rw [h1]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hL1 hT0.le
    calc |v| = |(v - X) + X| := by rw [sub_add_cancel]
      _ ≤ |v - X| + |X| := abs_add_le _ _
      _ ≤ 4 * Real.pi * D * E * TMA.Dsc T + |w.kap1| * E * TMA.Dsc T :=
          add_le_add (hb.trans hDle) hXle
      _ = (|w.kap1| + 4 * Real.pi * D) * E * TMA.Dsc T := by ring
      _ ≤ c * (ε / c) * TMA.Dsc T := by
          apply mul_le_mul_of_nonneg_right _ hD0
          exact mul_le_mul (by rw [hc]; linarith) hE' hE0 hc0.le
      _ = ε * TMA.Dsc T := by field_simp

/-! ### The small-prime part of a kernel polynomial -/

/-- The harmonic sum up to `⌊T^s⌋`. -/
theorem sum_inv_le {s T : ℝ} (hT : 1 ≤ T) (hs : s ≤ 1) :
    ∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, 1 / (n:ℝ) ≤ 1 + Real.log T := by
  have h1 := BHB.Arith.sum_dtau_div_le 1 ⌊T ^ s⌋₊
  rw [pow_one] at h1
  have h2 : ∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, 1 / (n:ℝ) =
      ∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, BHB.Arith.dtau 1 n / (n:ℝ) :=
    Finset.sum_congr rfl fun n hn => by
      rw [BHB.Arith.dtau_one (by have := (Finset.mem_Icc.mp hn).1; omega)]
  have h3 : Real.log (⌊T ^ s⌋₊ : ℝ) ≤ Real.log T := log_floor_le (θ := s) hT hs
  rw [h2]
  linarith

/-- Energy of the small-prime part of a kernel polynomial at the threshold `T^δ`. -/
theorem tiny_energy_le {r : ℕ} {K : (Fin r → ℝ) → ℝ} {A s δ T : ℝ} (hA : 0 ≤ A)
    (hK : ∀ u, |K u| ≤ A) (hT : 1 < T) (hs : s ≤ 1) :
    ∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, tinyCoef (T ^ δ) (WPD.kernCoef r K T) n ^ 2 / (n:ℝ) ≤
      A ^ 2 * δ ^ 2 * (1 + Real.log T) := by
  have hL : 0 < Real.log T := Real.log_pos hT
  have hT0 : (0:ℝ) < T := by linarith
  have key : ∀ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊,
      tinyCoef (T ^ δ) (WPD.kernCoef r K T) n ^ 2 / (n:ℝ) ≤ A ^ 2 * δ ^ 2 * (1 / (n:ℝ)) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
    rw [div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    by_cases h0 : tinyCoef (T ^ δ) (WPD.kernCoef r K T) n = 0
    · rw [h0, zero_pow two_ne_zero]; positivity
    · obtain ⟨-, p, hp, hpY⟩ := tinyCoef_ne_zero h0
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hp0 : (0:ℝ) < p := by exact_mod_cast hpp.pos
      have hup : un T p ≤ δ := by
        unfold un
        rw [div_le_iff₀ hL, ← Real.log_rpow hT0]
        exact Real.log_le_log hp0 hpY.le
      have hup0 : 0 ≤ un T p := un_nonneg' hT p
      have hnT : (n:ℝ) ≤ T := by
        have h1 : (n:ℝ) ≤ (⌊T ^ s⌋₊ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
        have h2 : (⌊T ^ s⌋₊ : ℝ) ≤ T ^ s := Nat.floor_le (Real.rpow_nonneg hT0.le s)
        have h3 : T ^ s ≤ T ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hT.le hs
        rw [Real.rpow_one] at h3
        linarith
      have hle1 : ∀ q ∈ n.primeFactors, un T q ≤ 1 := by
        intro q hq
        have hqn : q ≤ n := Nat.le_of_dvd hn1 (Nat.dvd_of_mem_primeFactors hq)
        have hq0 : (0:ℝ) < q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos
        unfold un
        rw [div_le_one hL]
        exact Real.log_le_log hq0 ((by exact_mod_cast hqn : (q:ℝ) ≤ n).trans hnT)
      have hprod : ∏ q ∈ n.primeFactors, un T q ≤ δ := by
        rw [← Finset.mul_prod_erase _ _ hp]
        calc un T p * ∏ q ∈ n.primeFactors.erase p, un T q ≤ δ * 1 :=
              mul_le_mul hup
                (Finset.prod_le_one₀ (fun q _ => un_nonneg' hT q)
                  (fun q hq => hle1 q (Finset.mem_of_mem_erase hq)))
                (Finset.prod_nonneg fun q _ => un_nonneg' hT q) (hup0.trans hup)
          _ = δ := mul_one δ
      have habs : |tinyCoef (T ^ δ) (WPD.kernCoef r K T) n| ≤ A * δ :=
        (abs_tinyCoef_le _ _ n).trans ((WPD.DeltaAux.abs_kernCoef_le hA hK hT n).trans
          (mul_le_mul_of_nonneg_left hprod hA))
      calc tinyCoef (T ^ δ) (WPD.kernCoef r K T) n ^ 2
          = |tinyCoef (T ^ δ) (WPD.kernCoef r K T) n| ^ 2 := (sq_abs _).symm
        _ ≤ (A * δ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = A ^ 2 * δ ^ 2 := by ring
  calc ∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, tinyCoef (T ^ δ) (WPD.kernCoef r K T) n ^ 2 / (n:ℝ)
      ≤ ∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, A ^ 2 * δ ^ 2 * (1 / (n:ℝ)) := Finset.sum_le_sum key
    _ = A ^ 2 * δ ^ 2 * ∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, 1 / (n:ℝ) := by rw [Finset.mul_sum]
    _ ≤ A ^ 2 * δ ^ 2 * (1 + Real.log T) :=
        mul_le_mul_of_nonneg_left (sum_inv_le hT.le hs) (by positivity)

/-- The small-prime part of a kernel polynomial has mean square zero over the zeros. -/
theorem tiny_sq_zero (rh : RiemannHypothesis) (w : TMA.HeightWeight) {r : ℕ}
    {K : (Fin r → ℝ) → ℝ} {A s : ℝ} (hA : 0 ≤ A) (hK : ∀ u, |K u| ≤ A) (hs : 0 < s) (hs' : s < 1)
    (hsupp : ∀ u, K u ≠ 0 → ∑ i, u i ≤ s) (δ : ℝ → ℝ)
    (hδ : Tendsto (fun T : ℝ => δ T ^ 2 * (1 + Real.log T)) atTop (𝓝 0)) :
    MomentLimit w (fun T z => ‖WPD.Xpoly (tinyCoef (T ^ δ T) (WPD.kernCoef r K T)) z‖ ^ 2) 0 := by
  let a : ℝ → ℕ → ℝ := fun T => tinyCoef (T ^ δ T) (WPD.kernCoef r K T)
  have hne : ∀ T n, a T n ≠ 0 → WPD.kernCoef r K T n ≠ 0 := fun T n h => (tinyCoef_ne_zero h).1
  have h1 : ∀ᶠ T : ℝ in atTop, ∀ n, a T n ≠ 0 → 1 ≤ n ∧ (n:ℝ) ≤ T ^ s := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT n hn
    obtain ⟨h1, h2, -⟩ := WPD.XuAux.kernCoef_supp hsupp hT (hne T n hn)
    exact ⟨h1, h2⟩
  have h2 : ∀ᶠ T : ℝ in atTop, sigma2 (a T) (a T) ⌊T ^ s⌋₊ = 0 :=
    Eventually.of_forall fun T => sigma2_self_zero
      (fun n hn => WPD.DeltaAux.card_of_kernCoef_ne_zero (hne T n hn)) _
  have h3 : Tendsto (fun T : ℝ => ∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, a T n ^ 2 / (n:ℝ)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun T : ℝ => A ^ 2 * (δ T ^ 2 * (1 + Real.log T))) atTop (𝓝 0) := by
      simpa using hδ.const_mul (A ^ 2)
    refine squeeze_zero' ?_ ?_ hlim
    · exact Eventually.of_forall fun T => Finset.sum_nonneg fun n _ =>
        div_nonneg (sq_nonneg _) (Nat.cast_nonneg n)
    · filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
      have := tiny_energy_le (r := r) (K := K) (δ := δ T) hA hK hT hs'.le
      calc ∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, a T n ^ 2 / (n:ℝ)
          ≤ A ^ 2 * δ T ^ 2 * (1 + Real.log T) := this
        _ = A ^ 2 * (δ T ^ 2 * (1 + Real.log T)) := by ring
  have h0 := small_energy_zero rh w hs hs' a h1 h2 h3
  refine WPD.DeltaAux.momentLimit_congr_ev ?_ h0
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT z
  rw [WPD.XuAux.Xpoly_eq_sum (S := Finset.Icc 1 ⌊T ^ s⌋₊)
    (fun n hn => WPD.XuAux.kernCoef_mem_Icc hsupp hT (hne T n hn))]

/-- Zero mean of a field with a Gram limit against the small-prime part of a kernel polynomial
(no conjugation). -/
theorem tiny_cross_zero (rh : RiemannHypothesis) (w : TMA.HeightWeight) {f : ℝ → ℂ → ℂ} {G : ℝ}
    (hf : MomentLimit w (fun T z => (f T z * star (f T z)).re) G) {r : ℕ}
    {K : (Fin r → ℝ) → ℝ} {A s : ℝ} (hA : 0 ≤ A) (hK : ∀ u, |K u| ≤ A) (hs : 0 < s) (hs' : s < 1)
    (hsupp : ∀ u, K u ≠ 0 → ∑ i, u i ≤ s) (δ : ℝ → ℝ)
    (hδ : Tendsto (fun T : ℝ => δ T ^ 2 * (1 + Real.log T)) atTop (𝓝 0)) :
    MomentLimit w (fun T z => (f T z * WPD.Xpoly (tinyCoef (T ^ δ T) (WPD.kernCoef r K T)) z).re) 0 := by
  have hg : MomentLimit w (fun T z =>
      (star (WPD.Xpoly (tinyCoef (T ^ δ T) (WPD.kernCoef r K T)) z) *
        star (star (WPD.Xpoly (tinyCoef (T ^ δ T) (WPD.kernCoef r K T)) z))).re) 0 :=
    MomentLimit.congr (fun T z => by
      rw [WPD.DeltaAux.re_mul_star_self, norm_star])
      (tiny_sq_zero rh w hA hK hs hs' hsupp δ hδ)
  exact MomentLimit.congr (fun T z => by rw [star_star])
    (WPD.DeltaAux.cross_zero w hf hg)

#print axioms small_energy_zero
#print axioms tiny_sq_zero
#print axioms tiny_cross_zero
end Frontier580
end
