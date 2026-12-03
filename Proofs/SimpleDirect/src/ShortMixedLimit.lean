/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Limit of the public main term for the triple (mollifier of taper power `n + 1` and length `θ`,
   forward one-prime kernel `K_v` with the primes below `T^δ(T)` removed, conjugated one-prime
   kernel `K_w`). With `m₁ = ∫ v K_v`, `m₂/2 = ∫ v² K_v / 2`, `I_p = θ / (n + 2)` and `mp` the limit
   of the main term of the mollifier alone, the limit is
     `(∫ K_w u K_v) mp
      + (∫ K_w (u - 1) + ∫ K_w P_θ(u) - I_p ∫ K_w + ∫∫ K_w(u) P_θ(u + t) dt du) m₁
      + (∫ K_w - ∫ K_w P_θ(u)) m₂ / 2`,
   where `P_θ(u) = (1 - u/θ)^{n+1}` on `[0, θ]` and `0` beyond. -/
import ShortMixedSums
noncomputable section
open MeasureTheory Filter Topology Distinct67 Distinct67.WPB.MB Distinct67.WPD.MMAux
open BHB (Krange ymol)
open scoped BigOperators
namespace Frontier580
set_option maxRecDepth 100000

/-! ### Pure algebra -/

theorem triple_algebra (S : Finset ℕ) (α κ u π ω : ℕ → ℝ) (L m0 sm v1 v2 : ℝ) (hL : L ≠ 0) :
    L⁻¹ ^ 2 * ∑ p ∈ S, L⁻¹ * α p * (κ p * (L ^ 2 * m0) +
        ((u p * L - L) - L * (-π p) + L * sm + ω p) * (L * v1) + (1 + -π p) * (L ^ 2 * v2)) =
      (L⁻¹ * ∑ p ∈ S, α p * κ p) * m0 +
        (((L⁻¹ * ∑ p ∈ S, α p * (u p - 1) + L⁻¹ * ∑ p ∈ S, α p * π p) +
          (L⁻¹ * ∑ p ∈ S, α p) * sm) + L⁻¹ ^ 2 * ∑ p ∈ S, α p * ω p) * v1 +
        (L⁻¹ * ∑ p ∈ S, α p - L⁻¹ * ∑ p ∈ S, α p * π p) * v2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    simp only [Finset.sum_insert hp]
    have e : L⁻¹ ^ 2 * (L⁻¹ * α p * (κ p * (L ^ 2 * m0) +
        ((u p * L - L) - L * (-π p) + L * sm + ω p) * (L * v1) + (1 + -π p) * (L ^ 2 * v2))) =
        (L⁻¹ * (α p * κ p)) * m0 +
          (((L⁻¹ * (α p * (u p - 1)) + L⁻¹ * (α p * π p)) + (L⁻¹ * α p) * sm) +
            L⁻¹ ^ 2 * (α p * ω p)) * v1 + (L⁻¹ * α p - L⁻¹ * (α p * π p)) * v2 := by
      field_simp
      ring
    linear_combination ih + e

/-! ### Regularity of the integrands -/

theorem support_one {K : (Fin 1 → ℝ) → ℝ} (hK : FnRegular K) {R : ℝ}
    (hKR : ∀ u, K u ≠ 0 → ∑ i, u i ≤ R) (x : Fin 1 → ℝ) (hx : K x ≠ 0) (i : Fin 1) :
    0 ≤ x i ∧ x i ≤ R := by
  obtain ⟨R₀, hR₀⟩ := hK.supp
  refine ⟨(hR₀ x hx i).1, ?_⟩
  have h := hKR x hx
  rw [Fin.sum_univ_one] at h
  rw [Fin.eq_zero i]
  exact h

theorem regular_mul_coord {Kv Kw : (Fin 1 → ℝ) → ℝ} (hKv : FnRegular Kv) (hKw : FnRegular Kw)
    {R : ℝ} (hR : 0 ≤ R) (hKvR : ∀ u, Kv u ≠ 0 → ∑ i, u i ≤ R) :
    FnRegular (fun x : Fin 1 → ℝ => Kw x * (x 0 * Kv x)) := by
  obtain ⟨CKv, hCKv⟩ := hKv.bdd
  have hCKv0 : 0 ≤ CKv := (abs_nonneg _).trans (hCKv 0)
  refine fnRegular_mul_of hKw ((measurable_pi_apply 0).mul hKv.meas) ⟨R * CKv, fun u => ?_⟩ ?_
  · by_cases h0 : Kv u = 0
    · rw [h0, mul_zero, abs_zero]
      exact mul_nonneg hR hCKv0
    · obtain ⟨h1, h2⟩ := support_one hKv hKvR u h0 0
      rw [abs_mul, abs_of_nonneg h1]
      exact mul_le_mul h2 (hCKv u) (abs_nonneg _) hR
  · exact hKv.ae_cont.mono fun u hu => (continuous_apply 0).continuousAt.mul hu

/-- The two-variable integrand of the term with the conjugated prime inside the mollifier. -/
def pairKernel (n : ℕ) (θ : ℝ) (Kw : (Fin 1 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  Kw (fun _ => x 0) * ind (x 1) * Pc (Polynomial.X ^ (n + 1)) θ (x 0 + x 1)

theorem pairKernel_regular (n : ℕ) {θ h : ℝ} (hθ : 0 < θ) {Kw : (Fin 1 → ℝ) → ℝ}
    (hKw : FnRegular Kw) (hKwh : ∀ u, Kw u ≠ 0 → ∑ i, u i ≤ h) :
    FnRegular (pairKernel n θ Kw) ∧
      ∀ x, pairKernel n θ Kw x ≠ 0 → ∀ i, 0 ≤ x i ∧ x i ≤ max h θ := by
  have hP : Polynomial.eval 0 (Polynomial.X ^ (n + 1) : Polynomial ℝ) = 0 := by simp
  obtain ⟨CKw, hCKw⟩ := hKw.bdd
  have hproj : Continuous (fun x : Fin 2 → ℝ => fun _ : Fin 1 => x 0) :=
    continuous_pi fun _ => continuous_apply 0
  have hs : ∀ x : Fin 2 → ℝ, Kw (fun _ => x 0) * ind (x 1) *
      Pc (Polynomial.X ^ (n + 1)) θ (x 0 + x 1) ≠ 0 → ∀ i, 0 ≤ x i ∧ x i ≤ max h θ := by
    intro x hx i
    have hK : Kw (fun _ => x 0) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
    have hI : ind (x 1) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
    have hPc : Pc (Polynomial.X ^ (n + 1)) θ (x 0 + x 1) ≠ 0 := right_ne_zero_of_mul hx
    obtain ⟨h0, h0'⟩ := support_one hKw hKwh (fun _ => x 0) hK 0
    have h1 : 0 ≤ x 1 := by
      by_contra hneg
      exact hI (ind_of_neg (not_le.mp hneg))
    have h2 : x 0 + x 1 < θ := by
      by_contra hge
      exact hPc (Pc_eq_zero hP hθ (not_lt.mp hge))
    fin_cases i
    · exact ⟨h0, h0'.trans (le_max_left _ _)⟩
    · exact ⟨h1, (by linarith : x 1 ≤ θ).trans (le_max_right _ _)⟩
  refine ⟨?_, hs⟩
  refine fnRegular_of_mul (A := fun x : Fin 2 → ℝ => Kw (fun _ => x 0) * ind (x 1))
    (B := fun x : Fin 2 → ℝ => Pc (Polynomial.X ^ (n + 1)) θ (x 0 + x 1))
    ((hKw.meas.comp hproj.measurable).mul (ind_measurable.comp (measurable_pi_apply 1)))
    (CA := CKw) ?_ ?_ ?_ (R := max h θ) hs
  · intro x
    rw [abs_mul, abs_of_nonneg (ind_nonneg _)]
    calc |Kw (fun _ => x 0)| * ind (x 1) ≤ CKw * 1 :=
          mul_le_mul (hCKw _) (ind_le_one _) (ind_nonneg _) ((abs_nonneg _).trans (hCKw 0))
      _ = CKw := mul_one _
  · have h1 : ∀ᵐ x : Fin 2 → ℝ, ContinuousAt Kw (fun i : Fin 1 => x (Fin.castAdd 1 i)) :=
      ae_castAdd_of_ae (d := 1) (r := 1) hKw.ae_cont
    filter_upwards [h1, ae_coord_ne_zero (1 : Fin 2)] with x hx1 hx2
    have e : (fun i : Fin 1 => x (Fin.castAdd 1 i)) = fun _ : Fin 1 => x 0 := by
      funext i
      rw [Fin.eq_zero i]
      rfl
    rw [e] at hx1
    refine ContinuousAt.mul (ContinuousAt.comp (g := Kw)
      (f := fun x : Fin 2 → ℝ => fun _ : Fin 1 => x 0) hx1 hproj.continuousAt) ?_
    exact ContinuousAt.comp (f := fun y : Fin 2 → ℝ => y 1) (g := ind) (ind_continuousAt hx2)
      (continuous_apply 1).continuousAt
  · exact (Pc_continuous _ θ).comp (by fun_prop)

/-! ### Facts at fixed height -/

theorem kern_supp_prime {K : (Fin 1 → ℝ) → ℝ} {R T : ℝ} (hKR : ∀ u, K u ≠ 0 → ∑ i, u i ≤ R)
    (hT : 1 < T) {m : ℕ} (hm : WPD.kernCoef 1 K T m ≠ 0) :
    m.Prime ∧ m ∈ Finset.Icc 1 ⌊T ^ R⌋₊ := by
  obtain ⟨hsq, hc⟩ := WPD.DeltaAux.card_of_kernCoef_ne_zero hm
  exact ⟨prime_of_card_one hsq hc, WPD.XuAux.kernCoef_mem_Icc hKR hT hm⟩

theorem abs_kern_one_le {K : (Fin 1 → ℝ) → ℝ} (hK : FnRegular K) {R C T : ℝ} (hR : 0 ≤ R)
    (hC : ∀ u, |K u| ≤ C) (hKR : ∀ u, K u ≠ 0 → ∑ i, u i ≤ R) (hT : 1 < T) (m : ℕ) :
    |WPD.kernCoef 1 K T m| ≤ R * C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  by_cases h0 : WPD.kernCoef 1 K T m = 0
  · rw [h0, abs_zero]; exact mul_nonneg hR hC0
  · obtain ⟨hp, hmem⟩ := kern_supp_prime hKR hT h0
    have hmK : m ∈ Krange R T := hmem
    rw [kern_one_prime K T hp, abs_mul, abs_of_nonneg (un_nonneg' hT m)]
    exact mul_le_mul (un_le_of_mem hT hmK) (hC _) (abs_nonneg _) hR

theorem molB_supp {n : ℕ} {θ T : ℝ} (hT : 1 < T) {k : ℕ} (hk : molB n θ T k ≠ 0) :
    k ∈ Krange θ T := by
  obtain ⟨h1, h2, -⟩ := molCoef_supp hT (le_refl θ) hk
  exact Finset.mem_Icc.mpr ⟨h1, h2⟩

theorem abs_molB_le_one' (n : ℕ) {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) (k : ℕ) :
    |molB n θ T k| ≤ 1 := by
  by_cases hk : k ∈ Krange θ T
  · exact abs_molB_le_one n hθ hT hk
  · have h0 : molB n θ T k = 0 := by
      by_contra h
      exact hk (molB_supp hT h)
    rw [h0, abs_zero]
    norm_num

/-- The sum of `|a_p / p|` over the primes for a one-prime kernel array. -/
theorem sum_abs_kern_div_le {K : (Fin 1 → ℝ) → ℝ} {h C T : ℝ} (hh : 0 ≤ h)
    (hC : ∀ u, |K u| ≤ C) (hT : 1 < T) :
    ∑ p ∈ (Finset.Icc 1 ⌊T ^ h⌋₊).filter Nat.Prime, |WPD.kernCoef 1 K T p / p| ≤
      C * ((Real.log T)⁻¹ * (h * Real.log T + (Real.log 4 + 4))) := by
  have hL : 0 < Real.log T := Real.log_pos hT
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  calc ∑ p ∈ (Finset.Icc 1 ⌊T ^ h⌋₊).filter Nat.Prime, |WPD.kernCoef 1 K T p / p|
      ≤ ∑ p ∈ (Finset.Icc 1 ⌊T ^ h⌋₊).filter Nat.Prime, C * ((Real.log T)⁻¹ * |lam p|) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpp := (Finset.mem_filter.mp hp).2
        have hp0 : (0:ℝ) < p := by exact_mod_cast hpp.pos
        rw [kern_one_prime K T hpp, abs_of_nonneg (lam_nonneg p)]
        have e : un T p * K (fun _ => un T p) / (p:ℝ) =
            K (fun _ => un T p) * ((Real.log T)⁻¹ * lam p) := by
          unfold un lam
          field_simp
        rw [e, abs_mul, abs_of_nonneg (mul_nonneg (inv_pos.mpr hL).le (lam_nonneg p))]
        exact mul_le_mul_of_nonneg_right (hC _) (mul_nonneg (inv_pos.mpr hL).le (lam_nonneg p))
    _ = C * ((Real.log T)⁻¹ * ∑ p ∈ (Finset.Icc 1 ⌊T ^ h⌋₊).filter Nat.Prime, |lam p|) := by
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ C * ((Real.log T)⁻¹ * (h * Real.log T + (Real.log 4 + 4))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (sum_lam_le hT hh) (inv_pos.mpr hL).le) hC0

#print axioms triple_algebra
#print axioms pairKernel_regular
#print axioms sum_abs_kern_div_le
end Frontier580
end
