/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   A crude bound for the arithmetic main term `Main1` of an arbitrary bounded coefficient family.
   The inner sums `Uk` of the public Bui-Heath-Brown main term satisfy
     |Uk w T k l| ≤ C k T (1 + log (k l T))²,
   by the decay of the height weight (`tameBy_Hsym`) and the elementary bound
   `|acoef K N| ≤ (log N)² + log K log N`. With the public divisor form of the inner sum this
   bounds `Main1` by `T log² T` times a weighted sum of the coefficients in which each coefficient
   `c_K` carries `1 / K` and the divisor weight `∑_{q | K} μ²(q) q / φ(q)`. No cancellation is
   used, so the bound is useful only for coefficient families whose weighted sum is small. -/
import ShortFirstMoment
noncomputable section
open MeasureTheory Filter Topology Distinct67 BHB BHB.MT
open scoped BigOperators
namespace Frontier580
set_option maxRecDepth 100000

theorem sum_inv_sq_le {u : ℝ} (hu : 0 < u) (N : ℕ) :
    ∑ m ∈ Finset.range N, 1 / (1 + ((m:ℝ) + 1) * u) ^ 2 ≤ 1 / u := by
  have key : ∀ N : ℕ, ∑ m ∈ Finset.range N, 1 / (1 + ((m:ℝ) + 1) * u) ^ 2 ≤
      1 / u - 1 / (u * (1 + (N:ℝ) * u)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have h1 : 0 < 1 + (N:ℝ) * u := by positivity
      have h2 : 0 < 1 + ((N:ℝ) + 1) * u := by positivity
      have e : 1 / (u * (1 + (N:ℝ) * u)) - 1 / (u * (1 + ((N + 1 : ℕ) : ℝ) * u)) =
          1 / ((1 + (N:ℝ) * u) * (1 + ((N:ℝ) + 1) * u)) := by
        push_cast; field_simp; ring
      have hle : (1 + (N:ℝ) * u) * (1 + ((N:ℝ) + 1) * u) ≤ (1 + ((N:ℝ) + 1) * u) ^ 2 := by
        rw [pow_two]; exact mul_le_mul_of_nonneg_right (by nlinarith) h2.le
      have step : 1 / (1 + ((N:ℝ) + 1) * u) ^ 2 ≤
          1 / ((1 + (N:ℝ) * u) * (1 + ((N:ℝ) + 1) * u)) :=
        one_div_le_one_div_of_le (by positivity) hle
      linarith
  have h0 : 0 ≤ 1 / (u * (1 + (N:ℝ) * u)) := by positivity
  linarith [key N]

/-- Crude bound for the inner sums of the main term, uniform in `k`, `l` and `T ≥ 1`. -/
theorem abs_Uk_le (w : BHB.Weight) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → ∀ k l : ℕ, 1 ≤ k → 1 ≤ l →
    |Uk w T k l| ≤ C * ((k:ℝ) * T) * (1 + Real.log ((k:ℝ) * l * T)) ^ 2 := by
  obtain ⟨C0, hC0⟩ := tameBy_Hsym w
  have hC0n : 0 ≤ C0 := hC0.nonneg
  refine ⟨C0, hC0n, fun T hT k l hk hl => ?_⟩
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hl1 : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hk0 : (0:ℝ) < k := by linarith
  have hl0 : (0:ℝ) < l := by linarith
  have hT0 : (0:ℝ) < T := by linarith
  have hπ : 0 < Real.pi := Real.pi_pos
  have hπ3 : (3:ℝ) < Real.pi := Real.pi_gt_three
  set u : ℝ := 2 * Real.pi / ((k:ℝ) * T) with hu
  have hu0 : 0 < u := by positivity
  have hkl1 : (1:ℝ) ≤ (k:ℝ) * l := one_le_mul_of_one_le_of_one_le hk1 hl1
  have hklT : (1:ℝ) ≤ (k:ℝ) * l * T := one_le_mul_of_one_le_of_one_le hkl1 hT
  set Λ : ℝ := Real.log ((k:ℝ) * l * T) with hΛ
  have hΛ0 : 0 ≤ Λ := Real.log_nonneg hklT
  have hkl : 1 ≤ k * l := Nat.mul_pos hk hl
  let f : ℕ → ℝ := fun m => if Nat.Coprime m k then Hk w T k m * acoef (k * l) (l * m) else 0
  have hf : Summable f := by
    have ha : ∀ m : ℕ, |acoef (k * l) (l * m)| ≤
        ((1 + Real.log ((k * l : ℕ) : ℝ)) * (l:ℝ) ^ 2) * (1 + (m:ℝ)) ^ 2 := by
      intro m
      refine (abs_acoef_le hkl (l * m)).trans ?_
      have hlog : 0 ≤ 1 + Real.log ((k * l : ℕ) : ℝ) := by
        have := Real.log_natCast_nonneg (k * l); linarith
      have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
      have h1 : (1 + ((l * m : ℕ) : ℝ)) ^ 2 ≤ (l:ℝ) ^ 2 * (1 + (m:ℝ)) ^ 2 := by
        push_cast
        have : 1 + (l:ℝ) * m ≤ l * (1 + m) := by nlinarith
        calc (1 + (l:ℝ) * m) ^ 2 ≤ ((l:ℝ) * (1 + m)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) this 2
          _ = (l:ℝ) ^ 2 * (1 + (m:ℝ)) ^ 2 := by ring
      calc (1 + Real.log ((k * l : ℕ) : ℝ)) * (1 + ((l * m : ℕ) : ℝ)) ^ 2
          ≤ (1 + Real.log ((k * l : ℕ) : ℝ)) * ((l:ℝ) ^ 2 * (1 + (m:ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 hlog
        _ = _ := by ring
    exact summable_Hk_mul_coprime w hT0 hk ha k
  -- the pointwise bound for m ≥ 1
  have hpt : ∀ m : ℕ, |f (m + 1)| ≤ 2 * C0 * (1 + Λ) ^ 2 * (1 / (1 + ((m:ℝ) + 1) * u) ^ 2) := by
    intro m
    set x : ℝ := ((m:ℝ) + 1) * u with hx
    have hx0 : 0 ≤ x := by positivity
    have hH : |Hk w T k (m + 1)| ≤ C0 / (1 + x) ^ 4 := by
      rw [Hk_eq]
      have e : ((m + 1 : ℕ) : ℝ) * (2 * Real.pi / ((k:ℝ) * T)) = x := by rw [hx, hu]; push_cast; ring
      rw [e]
      exact hC0.abs_le hx0
    have hm1 : (m:ℝ) + 1 ≤ (1 + x) * ((k:ℝ) * T) := by
      have e : (m:ℝ) + 1 = x * ((k:ℝ) * T) / (2 * Real.pi) := by
        rw [hx, hu]; field_simp
      rw [e, div_le_iff₀ (by positivity)]
      have hkT : 0 < (k:ℝ) * T := by positivity
      have a1 : x * ((k:ℝ) * T) ≤ (1 + x) * ((k:ℝ) * T) :=
        mul_le_mul_of_nonneg_right (by linarith) hkT.le
      have a2 : (1 + x) * ((k:ℝ) * T) ≤ (1 + x) * ((k:ℝ) * T) * (2 * Real.pi) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      linarith
    have hA0 : 0 ≤ Real.log ((l:ℝ) * ((m:ℝ) + 1)) := Real.log_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
    have hA : Real.log ((l:ℝ) * ((m:ℝ) + 1)) ≤ Λ + x := by
      have h1 : (l:ℝ) * ((m:ℝ) + 1) ≤ ((k:ℝ) * l * T) * (1 + x) :=
        calc (l:ℝ) * ((m:ℝ) + 1) ≤ (l:ℝ) * ((1 + x) * ((k:ℝ) * T)) :=
              mul_le_mul_of_nonneg_left hm1 hl0.le
          _ = ((k:ℝ) * l * T) * (1 + x) := by ring
      have h2 : Real.log ((l:ℝ) * ((m:ℝ) + 1)) ≤ Real.log (((k:ℝ) * l * T) * (1 + x)) :=
        Real.log_le_log (by positivity) h1
      have e2 : Real.log (((k:ℝ) * l * T) * (1 + x)) = Λ + Real.log (1 + x) :=
        Real.log_mul (by positivity) (by positivity)
      rw [e2] at h2
      have h3 : Real.log (1 + x) ≤ x := by
        have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + x by positivity); linarith
      linarith
    have hB0 : 0 ≤ Real.log ((k:ℝ) * l) := Real.log_nonneg hkl1
    have hB : Real.log ((k:ℝ) * l) ≤ Λ := by
      rw [hΛ]; exact Real.log_le_log (by positivity) (le_mul_of_one_le_right (by positivity) hT)
    have hac : |acoef (k * l) (l * (m + 1))| ≤ 2 * (1 + Λ) ^ 2 * (1 + x) ^ 2 := by
      rw [acoef_eq hkl]
      have hk2 := RE.kap2_le (l * (m + 1))
      have hk0' := RE.kap2_nonneg (l * (m + 1))
      have ec : ((l * (m + 1) : ℕ) : ℝ) = (l:ℝ) * ((m:ℝ) + 1) := by push_cast; ring
      have ek : ((k * l : ℕ) : ℝ) = (k:ℝ) * l := by push_cast; ring
      rw [ec] at hk2
      rw [ec, ek]
      set A := Real.log ((l:ℝ) * ((m:ℝ) + 1))
      set B := Real.log ((k:ℝ) * l)
      have hBA : 0 ≤ B * A := mul_nonneg hB0 hA0
      have h1 : |kap2 (l * (m + 1)) - B * A| ≤ kap2 (l * (m + 1)) + B * A := by
        rw [abs_le]; constructor <;> linarith
      have hΛx : 0 ≤ Λ + x := by linarith
      have q1 : A ^ 2 ≤ (Λ + x) ^ 2 := pow_le_pow_left₀ hA0 hA 2
      have q2 : B * A ≤ Λ * (Λ + x) := mul_le_mul hB hA hA0 hΛ0
      have q3 : Λ * (Λ + x) ≤ (Λ + x) ^ 2 := by
        rw [pow_two]; exact mul_le_mul_of_nonneg_right (by linarith) hΛx
      have h2 : kap2 (l * (m + 1)) + B * A ≤ 2 * (Λ + x) ^ 2 := by linarith
      have h3 : (Λ + x) ^ 2 ≤ (1 + Λ) ^ 2 * (1 + x) ^ 2 := by
        have : Λ + x ≤ (1 + Λ) * (1 + x) := by nlinarith [mul_nonneg hΛ0 hx0]
        calc (Λ + x) ^ 2 ≤ ((1 + Λ) * (1 + x)) ^ 2 := pow_le_pow_left₀ hΛx this 2
          _ = _ := by ring
      calc |kap2 (l * (m + 1)) - B * A| ≤ 2 * (Λ + x) ^ 2 := h1.trans h2
        _ ≤ 2 * ((1 + Λ) ^ 2 * (1 + x) ^ 2) := by linarith
        _ = 2 * (1 + Λ) ^ 2 * (1 + x) ^ 2 := by ring
    have hfm : |f (m + 1)| ≤ |Hk w T k (m + 1)| * |acoef (k * l) (l * (m + 1))| := by
      simp only [f]
      split_ifs
      · rw [abs_mul]
      · rw [abs_zero]; positivity
    have hx1 : 0 < 1 + x := by positivity
    calc |f (m + 1)| ≤ |Hk w T k (m + 1)| * |acoef (k * l) (l * (m + 1))| := hfm
      _ ≤ (C0 / (1 + x) ^ 4) * (2 * (1 + Λ) ^ 2 * (1 + x) ^ 2) :=
        mul_le_mul hH hac (abs_nonneg _) (by positivity)
      _ = 2 * C0 * (1 + Λ) ^ 2 * (1 / (1 + x) ^ 2) := by field_simp
  have hf0 : f 0 = 0 := by simp [f, Hk_zero]
  have habs : Summable (fun m => |f m|) := hf.abs
  have h1 : |Uk w T k l| ≤ ∑' m, |f m| := by
    have := norm_tsum_le_tsum_norm (f := f) (by simpa only [Real.norm_eq_abs] using habs)
    simpa only [Real.norm_eq_abs, Uk] using this
  have h2 : (∑' m, |f m|) = ∑' m, |f (m + 1)| := by
    rw [habs.tsum_eq_zero_add, hf0, abs_zero, zero_add]
  have h3 : (∑' m, |f (m + 1)|) ≤ 2 * C0 * (1 + Λ) ^ 2 * (1 / u) := by
    refine Real.tsum_le_of_sum_range_le (fun n => abs_nonneg _) fun N => ?_
    calc ∑ m ∈ Finset.range N, |f (m + 1)|
        ≤ ∑ m ∈ Finset.range N, 2 * C0 * (1 + Λ) ^ 2 * (1 / (1 + ((m:ℝ) + 1) * u) ^ 2) :=
          Finset.sum_le_sum fun m _ => hpt m
      _ = 2 * C0 * (1 + Λ) ^ 2 * ∑ m ∈ Finset.range N, 1 / (1 + ((m:ℝ) + 1) * u) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ 2 * C0 * (1 + Λ) ^ 2 * (1 / u) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_le hu0 N) (by positivity)
  have h4 : 2 * C0 * (1 + Λ) ^ 2 * (1 / u) ≤ C0 * ((k:ℝ) * T) * (1 + Λ) ^ 2 := by
    have e : 1 / u = (k:ℝ) * T / (2 * Real.pi) := by rw [hu]; field_simp
    rw [e]
    have hkT : 0 ≤ (k:ℝ) * T := by positivity
    have h5 : (k:ℝ) * T / (2 * Real.pi) ≤ (k:ℝ) * T / 2 := by
      apply div_le_div_of_nonneg_left hkT (by norm_num) (by linarith)
    calc 2 * C0 * (1 + Λ) ^ 2 * ((k:ℝ) * T / (2 * Real.pi))
        ≤ 2 * C0 * (1 + Λ) ^ 2 * ((k:ℝ) * T / 2) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = C0 * ((k:ℝ) * T) * (1 + Λ) ^ 2 := by ring
  linarith

/-- Divisor weight of the crude bound: `∑_{q | K} μ²(q) q / φ(q)`. -/
def divW (K : ℕ) : ℝ :=
  ∑ q ∈ K.divisors, |(ArithmeticFunction.moebius q : ℝ)| * (q : ℝ) / (Nat.totient q : ℝ)

theorem divW_nonneg (K : ℕ) : 0 ≤ divW K :=
  Finset.sum_nonneg fun q _ => by positivity

/-- Crude bound for the main term of an arbitrary bounded coefficient family: each coefficient
`c_K` enters with `1 / K` and the divisor weight `divW K`. -/
theorem norm_Main1_le (w : BHB.Weight) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : FortyBoxTrace.Family) (θ : ℝ),
    θ ≤ 1 → ∀ T : ℝ, 3 ≤ T →
    ‖FortyBoxTrace.BHB.Main1 g w.h θ T‖ ≤ C * T * Real.log T ^ 2 *
      ∑ K ∈ BHB.Krange θ T, |FortyBoxTrace.BHB.bcoef g θ T K| / (K:ℝ) * divW K := by
  obtain ⟨C0, hC0, hU⟩ := abs_Uk_le w
  refine ⟨9 * C0, by positivity, fun g θ hθ T hT => ?_⟩
  have hT1 : (1:ℝ) ≤ T := by linarith
  have hT0 : (0:ℝ) < T := by linarith
  have hL1 : 1 ≤ Real.log T :=
    (Real.le_log_iff_exp_le hT0).mpr ((Real.exp_one_lt_d9.trans (by norm_num)).le.trans hT)
  have hL0 : 0 ≤ Real.log T := by linarith
  have inner (K : ℕ) (hK : K ∈ BHB.Krange θ T) :
      |∑' m : ℕ, acoef K m * Hk w T K m * rmean K m| ≤ 9 * C0 * T * Real.log T ^ 2 * divW K := by
    have hK1 : 1 ≤ K := BHB.Red.one_le_of_mem_Krange hK
    have hK1' : (1:ℝ) ≤ K := by exact_mod_cast hK1
    have hK0 : (0:ℝ) < K := by linarith
    have hKT : (K:ℝ) ≤ T := by
      have h := BHB.Red.le_of_mem_Krange hT0.le hK
      have h2 : T ^ θ ≤ T ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 hθ
      rw [Real.rpow_one] at h2
      exact h.trans h2
    have hlog : Real.log ((K:ℝ) * T) ≤ 2 * Real.log T := by
      rw [Real.log_mul hK0.ne' hT0.ne']
      have := Real.log_le_log hK0 hKT
      linarith
    have hlog0 : 0 ≤ Real.log ((K:ℝ) * T) := Real.log_nonneg (by nlinarith)
    have hsq : (1 + Real.log ((K:ℝ) * T)) ^ 2 ≤ 9 * Real.log T ^ 2 := by
      have h1 : 1 + Real.log ((K:ℝ) * T) ≤ 3 * Real.log T := by linarith
      calc (1 + Real.log ((K:ℝ) * T)) ^ 2 ≤ (3 * Real.log T) ^ 2 :=
            pow_le_pow_left₀ (by linarith) h1 2
        _ = 9 * Real.log T ^ 2 := by ring
    rw [inner_eq_sum_divisors w hT0 hK1]
    have term (l : ℕ) (hl : l ∈ K.divisors) :
        |(ArithmeticFunction.moebius (K / l) : ℝ) / (Nat.totient (K / l) : ℝ) * Uk w T (K / l) l| ≤
          9 * C0 * T * Real.log T ^ 2 *
            (|(ArithmeticFunction.moebius (K / l) : ℝ)| * ((K / l : ℕ) : ℝ) / (Nat.totient (K / l) : ℝ)) := by
      have hlK : l ∣ K := (Nat.mem_divisors.mp hl).1
      have hl1 : 1 ≤ l := Nat.pos_of_mem_divisors hl
      have hq1 : 1 ≤ K / l := Nat.div_pos (Nat.le_of_dvd hK1 hlK) hl1
      have hq0 : (0:ℝ) < ((K / l : ℕ) : ℝ) := by exact_mod_cast hq1
      have hφ : (0:ℝ) < (Nat.totient (K / l) : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr hq1
      have e : ((K / l : ℕ) : ℝ) * (l:ℝ) = (K:ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hlK
      have hu := hU T hT1 (K / l) l hq1 hl1
      rw [e] at hu
      rw [abs_mul, abs_div, abs_of_pos hφ]
      calc |(ArithmeticFunction.moebius (K / l) : ℝ)| / (Nat.totient (K / l) : ℝ) * |Uk w T (K / l) l|
          ≤ |(ArithmeticFunction.moebius (K / l) : ℝ)| / (Nat.totient (K / l) : ℝ) *
              (C0 * (((K / l : ℕ) : ℝ) * T) * (9 * Real.log T ^ 2)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact hu.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
        _ = _ := by field_simp
    calc |∑ l ∈ K.divisors, (ArithmeticFunction.moebius (K / l) : ℝ) / (Nat.totient (K / l) : ℝ) *
            Uk w T (K / l) l|
        ≤ ∑ l ∈ K.divisors, |(ArithmeticFunction.moebius (K / l) : ℝ) / (Nat.totient (K / l) : ℝ) *
            Uk w T (K / l) l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l ∈ K.divisors, 9 * C0 * T * Real.log T ^ 2 *
            (|(ArithmeticFunction.moebius (K / l) : ℝ)| * ((K / l : ℕ) : ℝ) / (Nat.totient (K / l) : ℝ)) :=
          Finset.sum_le_sum term
      _ = 9 * C0 * T * Real.log T ^ 2 * divW K := by
          rw [← Finset.mul_sum, divW]
          congr 1
          exact Nat.sum_div_divisors K (fun q =>
            |(ArithmeticFunction.moebius q : ℝ)| * (q : ℝ) / (Nat.totient q : ℝ))
  rw [FortyBoxTrace.BHB.MT.Main1_eq_ofReal, Complex.norm_real, Real.norm_eq_abs]
  calc |∑ K ∈ BHB.Krange θ T, FortyBoxTrace.BHB.bcoef g θ T K / (K:ℝ) *
          ∑' m : ℕ, acoef K m * Hk w T K m * rmean K m|
      ≤ ∑ K ∈ BHB.Krange θ T, |FortyBoxTrace.BHB.bcoef g θ T K / (K:ℝ) *
          ∑' m : ℕ, acoef K m * Hk w T K m * rmean K m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ K ∈ BHB.Krange θ T, |FortyBoxTrace.BHB.bcoef g θ T K| / (K:ℝ) *
          (9 * C0 * T * Real.log T ^ 2 * divW K) := by
        refine Finset.sum_le_sum fun K hK => ?_
        have hK1 : (1:ℝ) ≤ K := by exact_mod_cast BHB.Red.one_le_of_mem_Krange hK
        rw [abs_mul, abs_div, abs_of_pos (by linarith : (0:ℝ) < K)]
        exact mul_le_mul_of_nonneg_left (inner K hK) (by positivity)
    _ = 9 * C0 * T * Real.log T ^ 2 *
          ∑ K ∈ BHB.Krange θ T, |FortyBoxTrace.BHB.bcoef g θ T K| / (K:ℝ) * divW K := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun K _ => by ring

/-! ### Small coefficient arrays have vanishing first moment -/

/-- A coefficient array as a bounded family: entries larger than one in absolute value are
replaced by zero. -/
def clampFamily (e : ℝ → ℕ → ℝ) : FortyBoxTrace.Family where
  coeff := fun _ T n => if |e T n| ≤ 1 then e T n else 0
  bounded := fun θ T k _ => by
    split_ifs with h
    · exact h
    · simp

theorem abs_clamp_le (e : ℝ → ℕ → ℝ) (θ T : ℝ) (n : ℕ) :
    |FortyBoxTrace.BHB.bcoef (clampFamily e) θ T n| ≤ |e T n| := by
  change |if |e T n| ≤ 1 then e T n else 0| ≤ |e T n|
  split_ifs
  · exact le_rfl
  · simp

/-- If a coefficient array of length below one half is eventually bounded by one and its weighted
sum `∑ |e_n| divW n / n` tends to zero, then the mean over the zeros of the real part of
`ζ′(z) (∑ e_n n^{-z}) / log T` tends to zero. -/
theorem small_family_zero (rh : RiemannHypothesis) (w : BHB.Weight) {θ : ℝ} (hθ : 0 < θ)
    (hθ' : θ < 1 / 2) (e : ℝ → ℕ → ℝ)
    (hb : ∀ᶠ T : ℝ in atTop, ∀ n ∈ BHB.Krange θ T, |e T n| ≤ 1)
    (hs : Tendsto (fun T => ∑ n ∈ BHB.Krange θ T, |e T n| / (n:ℝ) * divW n) atTop (𝓝 0)) :
    MomentLimit w.toHeightWeight (fun T z => (deriv riemannZeta z *
      (∑ n ∈ BHB.Krange θ T, ((e T n : ℝ) : ℂ) * (n : ℂ) ^ (-z)) / (Real.log T : ℂ)).re) 0 := by
  obtain ⟨C, hC0, hC⟩ := norm_Main1_le w
  have hmain : ∀ η > 0, ∀ᶠ T : ℝ in atTop,
      ‖FortyBoxTrace.BHB.Main1 (clampFamily e) w.h θ T‖ ≤ η * T * Real.log T ^ 2 := by
    intro η hη
    have hsm := (Metric.tendsto_nhds.mp hs) (η / (C + 1)) (by positivity)
    filter_upwards [hsm, eventually_ge_atTop (3 : ℝ)] with T hT h3
    have hT0 : (0:ℝ) < T := by linarith
    have hsum0 : 0 ≤ ∑ n ∈ BHB.Krange θ T, |e T n| / (n:ℝ) * divW n :=
      Finset.sum_nonneg fun n _ => mul_nonneg (div_nonneg (abs_nonneg _) (Nat.cast_nonneg n)) (divW_nonneg n)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum0] at hT
    have hle : ∑ K ∈ BHB.Krange θ T, |FortyBoxTrace.BHB.bcoef (clampFamily e) θ T K| / (K:ℝ) * divW K ≤
        ∑ n ∈ BHB.Krange θ T, |e T n| / (n:ℝ) * divW n :=
      Finset.sum_le_sum fun K _ => mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (abs_clamp_le e θ T K) (Nat.cast_nonneg K)) (divW_nonneg K)
    have hTL : 0 ≤ T * Real.log T ^ 2 := by positivity
    calc ‖FortyBoxTrace.BHB.Main1 (clampFamily e) w.h θ T‖
        ≤ C * T * Real.log T ^ 2 *
            ∑ K ∈ BHB.Krange θ T, |FortyBoxTrace.BHB.bcoef (clampFamily e) θ T K| / (K:ℝ) * divW K :=
          hC (clampFamily e) θ (by linarith) T h3
      _ ≤ C * T * Real.log T ^ 2 * (η / (C + 1)) :=
          mul_le_mul_of_nonneg_left (hle.trans hT.le) (by positivity)
      _ = (C / (C + 1)) * (η * (T * Real.log T ^ 2)) := by field_simp
      _ ≤ 1 * (η * (T * Real.log T ^ 2)) :=
          mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
      _ = η * T * Real.log T ^ 2 := by ring
  have h0 := first_moment_zero rh w (clampFamily e) hθ hθ' hmain
  refine WPD.DeltaAux.momentLimit_congr_ev ?_ h0
  filter_upwards [hb] with T hT z
  unfold firstField FortyBoxTrace.BHB.Bmol
  have e1 : ∀ n ∈ BHB.Krange θ T, FortyBoxTrace.BHB.bcoef (clampFamily e) θ T n = e T n := by
    intro n hn
    change (if |e T n| ≤ 1 then e T n else 0) = e T n
    rw [if_pos (hT n hn)]
  rw [Finset.sum_congr rfl fun n hn => by rw [e1 n hn]]

#print axioms abs_Uk_le
#print axioms norm_Main1_le
#print axioms small_family_zero
end Frontier580
end
