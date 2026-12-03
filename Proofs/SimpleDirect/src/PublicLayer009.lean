/- Public analytic layer from Kristian Muri Knausgård's Lean development "A formal proof, assuming the
   Riemann hypothesis, that at least 85.669% of the zeros of the Riemann zeta function are distinct"
   (28 November 2026, Apache-2.0), split by source section into modules for separate compilation.
   NOTICE.md reproduces the original notice and credits and records the one modified line.
   Redistributed by Michael Devine, mike@circumjovial.com, https://circumjovial.com
   SPDX-License-Identifier: Apache-2.0 -/
import PublicLayer008
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section Src_BHB_Arith_TypeIIAux1

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real

noncomputable section

namespace BHB.Arith.T2

theorem sum_norm_integral_le {G : ℝ → ℂ} (hG : Integrable G) (S : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ q, 0 ≤ w q) (P : (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (F : (q : ℕ) → DirichletCharacter ℂ q → ℝ → ℂ) (hF : ∀ q ψ, Continuous (F q ψ))
    (hFb : ∀ q ψ, ∃ b : ℝ, ∀ t, ‖F q ψ t‖ ≤ b) (D : ℝ)
    (hD : ∀ t, ∑ q ∈ S, w q * ∑ ψ ∈ P q, ‖F q ψ t‖ ≤ D) :
    ∑ q ∈ S, w q * ∑ ψ ∈ P q, ‖∫ t, G t * F q ψ t‖ ≤ (∫ t, ‖G t‖) * D := by
  have hint : ∀ q ψ, Integrable (fun t => ‖G t‖ * ‖F q ψ t‖) := by
    intro q ψ
    obtain ⟨b, hb⟩ := hFb q ψ
    refine Integrable.mul_bdd (c := b) hG.norm (hF q ψ).norm.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hb t
  have hint2 : ∀ q, Integrable (fun t => w q * ∑ ψ ∈ P q, ‖G t‖ * ‖F q ψ t‖) := fun q =>
    (integrable_finsetSum _ fun ψ _ => hint q ψ).const_mul _
  calc ∑ q ∈ S, w q * ∑ ψ ∈ P q, ‖∫ t, G t * F q ψ t‖
      ≤ ∑ q ∈ S, w q * ∑ ψ ∈ P q, ∫ t, ‖G t‖ * ‖F q ψ t‖ := by
        refine Finset.sum_le_sum fun q _ =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ψ _ => ?_) (hw q)
        refine le_trans (norm_integral_le_integral_norm _) (le_of_eq ?_)
        simp only [norm_mul]
    _ = ∫ t, ∑ q ∈ S, w q * ∑ ψ ∈ P q, ‖G t‖ * ‖F q ψ t‖ := by
        rw [integral_finsetSum _ fun q _ => hint2 q]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [integral_const_mul, integral_finsetSum _ fun ψ _ => hint q ψ]
    _ = ∫ t, ‖G t‖ * ∑ q ∈ S, w q * ∑ ψ ∈ P q, ‖F q ψ t‖ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun ψ _ => ?_
        ring
    _ ≤ ∫ t, ‖G t‖ * D := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => ?_) (hG.norm.mul_const D)
          (Filter.Eventually.of_forall fun t => ?_)
        · exact mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun q _ =>
            mul_nonneg (hw q) (Finset.sum_nonneg fun ψ _ => norm_nonneg _))
        · exact mul_le_mul_of_nonneg_left (hD t) (norm_nonneg _)
    _ = (∫ t, ‖G t‖) * D := integral_mul_const _ _

theorem norm_exp_I_mul (t x : ℝ) : ‖Complex.exp (I * t * x)‖ = 1 := by
  rw [Complex.norm_exp]
  simp

def tpoly (S : Finset ℕ) (α : ℕ → ℂ) {q : ℕ} (ψ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ m ∈ S, α m * Complex.exp (I * t * Real.log m) * ψ (m : ZMod q)

theorem continuous_tpoly (S : Finset ℕ) (α : ℕ → ℂ) {q : ℕ} (ψ : DirichletCharacter ℂ q) :
    Continuous (tpoly S α ψ) := by
  unfold tpoly
  fun_prop

theorem norm_tpoly_le (S : Finset ℕ) (α : ℕ → ℂ) {q : ℕ} (ψ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖tpoly S α ψ t‖ ≤ ∑ m ∈ S, ‖α m‖ := by
  unfold tpoly
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul, norm_mul, norm_exp_I_mul, mul_one]
  exact mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one ψ _)

theorem mellin_sep {G : ℝ → ℂ} (hG : Integrable G) (Hx : ℝ → ℂ)
    (hHx : ∀ x : ℝ, 0 < x → Hx x = ∫ t : ℝ, G t * Complex.exp (I * t * Real.log x))
    (S₁ S₂ : Finset ℕ) (h₁ : ∀ m ∈ S₁, 1 ≤ m) (h₂ : ∀ n ∈ S₂, 1 ≤ n) (α β : ℕ → ℂ) {c : ℝ}
    (hc : 0 < c) {q : ℕ} (ψ : DirichletCharacter ℂ q) :
    ∑ m ∈ S₁, ∑ n ∈ S₂, α m * β n * ψ (m : ZMod q) * ψ (n : ZMod q) * Hx (c * m * n)
      = ∫ t : ℝ, G t * (Complex.exp (I * t * Real.log c) * tpoly S₁ α ψ t * tpoly S₂ β ψ t) := by
  have hi : ∀ (z : ℂ) (x : ℝ), Integrable (fun t : ℝ => z * (G t * Complex.exp (I * t * x))) := by
    intro z x
    refine (Integrable.mul_bdd (c := 1) hG ?_ ?_).const_mul z
    · exact (by fun_prop : Continuous fun t : ℝ => Complex.exp (I * t * x)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun t => (norm_exp_I_mul t x).le
  have h1 : ∀ m ∈ S₁, ∀ n ∈ S₂,
      α m * β n * ψ (m : ZMod q) * ψ (n : ZMod q) * Hx (c * m * n)
        = ∫ t : ℝ, (α m * β n * ψ (m : ZMod q) * ψ (n : ZMod q)) *
            (G t * Complex.exp (I * t * (Real.log c + Real.log m + Real.log n : ℝ))) := by
    intro m hm n hn
    have hm' : (0 : ℝ) < m := by exact_mod_cast h₁ m hm
    have hn' : (0 : ℝ) < n := by exact_mod_cast h₂ n hn
    rw [integral_const_mul, hHx _ (by positivity), Real.log_mul (by positivity) hn'.ne',
      Real.log_mul hc.ne' hm'.ne']
  calc ∑ m ∈ S₁, ∑ n ∈ S₂, α m * β n * ψ (m : ZMod q) * ψ (n : ZMod q) * Hx (c * m * n)
      = ∑ m ∈ S₁, ∑ n ∈ S₂, ∫ t : ℝ, (α m * β n * ψ (m : ZMod q) * ψ (n : ZMod q)) *
            (G t * Complex.exp (I * t * (Real.log c + Real.log m + Real.log n : ℝ))) :=
        Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => h1 m hm n hn
    _ = ∑ m ∈ S₁, ∫ t : ℝ, ∑ n ∈ S₂, (α m * β n * ψ (m : ZMod q) * ψ (n : ZMod q)) *
            (G t * Complex.exp (I * t * (Real.log c + Real.log m + Real.log n : ℝ))) :=
        Finset.sum_congr rfl fun m _ => (integral_finsetSum _ fun n _ => hi _ _).symm
    _ = ∫ t : ℝ, ∑ m ∈ S₁, ∑ n ∈ S₂, (α m * β n * ψ (m : ZMod q) * ψ (n : ZMod q)) *
            (G t * Complex.exp (I * t * (Real.log c + Real.log m + Real.log n : ℝ))) :=
        (integral_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ => hi _ _).symm
    _ = _ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        simp only [tpoly]
        rw [mul_assoc (Complex.exp _), Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        push_cast
        rw [mul_add, mul_add, Complex.exp_add, Complex.exp_add]
        ring

open scoped Classical in

theorem mellin_core {G : ℝ → ℂ} (hG : Integrable G) (Hx : ℝ → ℂ)
    (hHx : ∀ x : ℝ, 0 < x → Hx x = ∫ t : ℝ, G t * Complex.exp (I * t * Real.log x))
    (Q M₁ N₁ M₂ N₂ : ℕ) (α β : ℕ → ℂ) (c : ℕ → ℝ) (hc : ∀ q ∈ Finset.Icc 1 Q, 0 < c q) :
    ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.IsPrimitive),
          ‖∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ∑ n ∈ Finset.Ioc M₂ (M₂ + N₂),
            α m * β n * ψ (m : ZMod q) * ψ (n : ZMod q) * Hx (c q * m * n)‖
      ≤ (∫ t, ‖G t‖) * (Real.sqrt ((π * N₁ + (Q : ℝ) ^ 2) * (π * N₂ + (Q : ℝ) ^ 2))
          * Real.sqrt (∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ‖α m‖ ^ 2)
          * Real.sqrt (∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), ‖β n‖ ^ 2)) := by
  set F : (q : ℕ) → DirichletCharacter ℂ q → ℝ → ℂ := fun q ψ t =>
    Complex.exp (I * t * Real.log (c q)) * tpoly (Finset.Ioc M₁ (M₁ + N₁)) α ψ t
      * tpoly (Finset.Ioc M₂ (M₂ + N₂)) β ψ t with hF
  have hnF : ∀ q (ψ : DirichletCharacter ℂ q) t, ‖F q ψ t‖
      = ‖tpoly (Finset.Ioc M₁ (M₁ + N₁)) α ψ t‖ * ‖tpoly (Finset.Ioc M₂ (M₂ + N₂)) β ψ t‖ := by
    intro q ψ t
    simp only [hF, norm_mul, norm_exp_I_mul, one_mul]
  have h1 : ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.IsPrimitive),
          ‖∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ∑ n ∈ Finset.Ioc M₂ (M₂ + N₂),
            α m * β n * ψ (m : ZMod q) * ψ (n : ZMod q) * Hx (c q * m * n)‖
      = ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.IsPrimitive),
          ‖∫ t : ℝ, G t * F q ψ t‖ := by
    refine Finset.sum_congr rfl fun q hq => ?_
    congr 1
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [mellin_sep hG Hx hHx _ _ (fun m hm => by rw [Finset.mem_Ioc] at hm; omega)
      (fun n hn => by rw [Finset.mem_Ioc] at hn; omega) α β (hc q hq) ψ]
  rw [h1]
  refine sum_norm_integral_le hG _ _ (fun q => by positivity) _ F ?_ ?_ _ ?_
  · intro q ψ
    simp only [hF]
    exact ((by fun_prop : Continuous fun t : ℝ => Complex.exp (I * t * Real.log (c q))).mul
      (continuous_tpoly _ _ _)).mul (continuous_tpoly _ _ _)
  · intro q ψ
    refine ⟨(∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ‖α m‖) * ∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), ‖β n‖,
      fun t => ?_⟩
    rw [hnF]
    exact mul_le_mul (norm_tpoly_le _ _ _ _) (norm_tpoly_le _ _ _ _) (norm_nonneg _)
      (Finset.sum_nonneg fun m _ => norm_nonneg _)
  · intro t
    have h := large_sieve_bilinear Q M₁ N₁ M₂ N₂ (fun m => α m * Complex.exp (I * t * Real.log m))
      (fun n => β n * Complex.exp (I * t * Real.log n))
    simp only [norm_mul, norm_exp_I_mul, mul_one] at h
    simp only [hnF, tpoly]
    exact h

theorem sqrt_sum_div_le (S : Finset ℕ) (α : ℕ → ℂ) (M : ℕ) (hM : ∀ m ∈ S, M + 1 ≤ m) :
    Real.sqrt (∑ m ∈ S, ‖α m / (m : ℂ) ^ 2‖ ^ 2)
      ≤ 1 / ((M : ℝ) + 1) ^ 2 * Real.sqrt (∑ m ∈ S, ‖α m‖ ^ 2) := by
  have hM0 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have h1 : ∑ m ∈ S, ‖α m / (m : ℂ) ^ 2‖ ^ 2
      ≤ (1 / ((M : ℝ) + 1) ^ 2) ^ 2 * ∑ m ∈ S, ‖α m‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have hm' : (M : ℝ) + 1 ≤ m := by exact_mod_cast hM m hm
    have hm0 : (0 : ℝ) < m := lt_of_lt_of_le hM0 hm'
    rw [norm_div, norm_pow, Complex.norm_natCast, div_pow, div_eq_mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [one_div, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity)
      (inv_anti₀ (by positivity) (pow_le_pow_left₀ hM0.le hm' 2)) 2
  refine le_trans (Real.sqrt_le_sqrt h1) (le_of_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

theorem min_sq_bounds {X P : ℝ} (hX : 1 ≤ X) (hP : 1 ≤ P) :
    min 1 ((X / P) ^ 2) * P ≤ X ∧ min 1 ((X / P) ^ 2) * Real.sqrt P ≤ Real.sqrt X := by
  have hP0 : 0 < P := by linarith
  have hX0 : 0 < X := by linarith
  have hsP : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP0
  rcases le_or_gt P X with h | h
  · have hu : min 1 ((X / P) ^ 2) ≤ 1 := min_le_left _ _
    constructor
    · calc min 1 ((X / P) ^ 2) * P ≤ 1 * P := mul_le_mul_of_nonneg_right hu hP0.le
        _ ≤ X := by linarith
    · calc min 1 ((X / P) ^ 2) * Real.sqrt P ≤ 1 * Real.sqrt P :=
            mul_le_mul_of_nonneg_right hu hsP.le
        _ ≤ Real.sqrt X := by rw [one_mul]; exact Real.sqrt_le_sqrt h
  · have hr1 : X / P ≤ 1 := by rw [div_le_one hP0]; exact h.le
    have hr0 : 0 ≤ X / P := by positivity
    have hu : min 1 ((X / P) ^ 2) ≤ X / P := le_trans (min_le_right _ _) (by nlinarith)
    constructor
    · calc min 1 ((X / P) ^ 2) * P ≤ X / P * P := mul_le_mul_of_nonneg_right hu hP0.le
        _ = X := div_mul_cancel₀ _ hP0.ne'
    · calc min 1 ((X / P) ^ 2) * Real.sqrt P ≤ X / P * Real.sqrt P :=
            mul_le_mul_of_nonneg_right hu hsP.le
        _ = X / Real.sqrt P := by
            rw [div_mul_eq_mul_div, div_eq_div_iff hP0.ne' hsP.ne', mul_assoc,
              Real.mul_self_sqrt hP0.le]
        _ ≤ Real.sqrt X := by
            rw [div_le_iff₀ hsP]
            calc X = Real.sqrt X * Real.sqrt X := (Real.mul_self_sqrt hX0.le).symm
              _ ≤ Real.sqrt X * Real.sqrt P :=
                mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h.le) (Real.sqrt_nonneg _)

theorem sqrt_add_sq_le {M Q : ℝ} (hM : 0 ≤ M) (hQ : 0 ≤ Q) :
    Real.sqrt (M + Q ^ 2) ≤ Real.sqrt M + Q := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 := Real.sq_sqrt hM
  have h2 := Real.sqrt_nonneg M
  nlinarith [mul_nonneg h2 hQ]

theorem box_term_le {X A M N Q : ℝ} (hX : 1 ≤ X) (hM : 1 ≤ M) (hN : 1 ≤ N) (hMA : M ≤ A)
    (hNA : N ≤ A) (hQ : 0 ≤ Q) :
    min 1 ((X / (M * N)) ^ 2) * Real.sqrt ((M + Q ^ 2) * (N + Q ^ 2)) * Real.sqrt (M * N)
      ≤ 2 * (X + Q * Real.sqrt (X * A) + Q ^ 2 * Real.sqrt X) := by
  have hM0 : 0 ≤ M := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hP : 1 ≤ M * N := by nlinarith
  obtain ⟨h1, h2⟩ := min_sq_bounds hX hP
  set u : ℝ := min 1 ((X / (M * N)) ^ 2) with hu
  have hu0 : 0 ≤ u := le_min zero_le_one (sq_nonneg _)
  have hsM : Real.sqrt M ≤ Real.sqrt A := Real.sqrt_le_sqrt hMA
  have hsN : Real.sqrt N ≤ Real.sqrt A := Real.sqrt_le_sqrt hNA
  have hsP : Real.sqrt (M * N) = Real.sqrt M * Real.sqrt N := Real.sqrt_mul hM0 N
  have hsXA : Real.sqrt (X * A) = Real.sqrt X * Real.sqrt A := Real.sqrt_mul hX0 A
  have hsq : Real.sqrt ((M + Q ^ 2) * (N + Q ^ 2))
      ≤ (Real.sqrt M + Q) * (Real.sqrt N + Q) := by
    rw [Real.sqrt_mul (by positivity)]
    exact mul_le_mul (sqrt_add_sq_le hM0 hQ) (sqrt_add_sq_le hN0 hQ) (Real.sqrt_nonneg _)
      (by positivity)
  have h3 : Real.sqrt (M * N) * Real.sqrt (M * N) = M * N := Real.mul_self_sqrt (by positivity)
  have hsP0 : 0 ≤ Real.sqrt (M * N) := Real.sqrt_nonneg _
  have hsX0 : 0 ≤ Real.sqrt X := Real.sqrt_nonneg _
  have hsA0 : 0 ≤ Real.sqrt A := Real.sqrt_nonneg _
  have hsM0 : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
  have hsN0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  calc u * Real.sqrt ((M + Q ^ 2) * (N + Q ^ 2)) * Real.sqrt (M * N)
      ≤ u * ((Real.sqrt M + Q) * (Real.sqrt N + Q)) * Real.sqrt (M * N) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hu0) hsP0
    _ = u * (M * N) + (u * Real.sqrt (M * N)) * (Q * (Real.sqrt M + Real.sqrt N))
          + (u * Real.sqrt (M * N)) * Q ^ 2 := by
        have e : M * N = (Real.sqrt M * Real.sqrt N) * (Real.sqrt M * Real.sqrt N) := by
          rw [← hsP, h3]
        rw [hsP, e]; ring
    _ ≤ X + Real.sqrt X * (Q * (Real.sqrt A + Real.sqrt A)) + Real.sqrt X * Q ^ 2 := by
        have ha : (u * Real.sqrt (M * N)) * (Q * (Real.sqrt M + Real.sqrt N))
            ≤ Real.sqrt X * (Q * (Real.sqrt A + Real.sqrt A)) :=
          mul_le_mul h2 (mul_le_mul_of_nonneg_left (add_le_add hsM hsN) hQ) (by positivity)
            hsX0
        have hb : (u * Real.sqrt (M * N)) * Q ^ 2 ≤ Real.sqrt X * Q ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        linarith
    _ ≤ 2 * (X + Q * Real.sqrt (X * A) + Q ^ 2 * Real.sqrt X) := by
        rw [hsXA]
        have : 0 ≤ Q ^ 2 * Real.sqrt X := by positivity
        nlinarith

theorem DB_of_box {α : ℕ → ℝ} {M : ℕ} (hα : ∀ m, α m ≠ 0 → M ≤ m ∧ m < 2 * M) :
    DB 1 (∑ m ∈ Finset.Ico M (2 * M), |α m|) α := by
  intro n
  have hB : 0 ≤ ∑ m ∈ Finset.Ico M (2 * M), |α m| := Finset.sum_nonneg fun m _ => abs_nonneg _
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  by_cases h : α n = 0
  · rw [h, abs_zero]
    exact mul_nonneg (mul_nonneg hB (by positivity)) (dtau_nonneg 1 n)
  · obtain ⟨h1, h2⟩ := hα n h
    rw [dtau_one (by omega), mul_one, pow_one]
    have h3 : |α n| ≤ ∑ m ∈ Finset.Ico M (2 * M), |α m| :=
      Finset.single_le_sum (f := fun m => |α m|) (fun m _ => abs_nonneg _)
        (Finset.mem_Ico.mpr ⟨h1, h2⟩)
    nlinarith

theorem TW0_box {H : ℝ → ℝ} (hH : Adm H) {α β : ℕ → ℝ} {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hα : ∀ m, α m ≠ 0 → M ≤ m ∧ m < 2 * M) (hβ : ∀ n, β n ≠ 0 → N ≤ n ∧ n < 2 * N) {c : ℝ}
    (hc : 0 < c) {q : ℕ} (ψ : DirichletCharacter ℂ q) :
    TW0 H (dconv α β) c ψ
      = ∑ m ∈ Finset.Ioc (M - 1) (M - 1 + M), ∑ n ∈ Finset.Ioc (N - 1) (N - 1 + N),
        (α m : ℂ) * (β n : ℂ) * ψ (m : ZMod q) * ψ (n : ZMod q) * (H (c * m * n) : ℂ) := by
  rw [(TW0_dconv hH (DB_of_box hα) (DB_of_box hβ) hc ψ).2]
  rw [tsum_eq_sum (s := Finset.Ioc (M - 1) (M - 1 + M) ×ˢ Finset.Ioc (N - 1) (N - 1 + N)),
    Finset.sum_product]
  intro p hp
  rw [Finset.mem_product, Finset.mem_Ioc, Finset.mem_Ioc] at hp
  by_cases h1 : α p.1 = 0
  · simp [h1]
  by_cases h2 : β p.2 = 0
  · simp [h2]
  exfalso
  have := hα _ h1
  have := hβ _ h2
  omega

theorem eps_pos {θ : ℝ} (hθ' : θ < 1 / 2) : 0 < eps θ := by unfold eps; linarith

theorem X0_eq {θ T : ℝ} (hT : 0 < T) : X0 θ T = T * T ^ θ * T ^ (2 * eps θ) := by
  unfold X0
  rw [Real.rpow_add hT, Real.rpow_add hT, Real.rpow_one]

theorem TW0_tail {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (H : ℝ → ℝ) (hH : Adm H) (s : ℕ) :
    ∃ C T₀ : ℝ, 0 < C ∧ 1 ≤ T₀ ∧ ∀ T ≥ T₀, ∀ (g₀ : ℕ) (B : ℝ) (b : ℕ → ℝ), 1 ≤ g₀ → 0 ≤ B →
      DB s B b → SuppGt (X0 θ T / g₀) b → ∀ (r q : ℕ) (ψ : DirichletCharacter ℂ q), 1 ≤ r →
      1 ≤ q → ((g₀ * r * q : ℕ) : ℝ) ≤ 2 * T ^ θ →
      ‖TW0 H b (2 * π / (q * r * T)) ψ‖ ≤ C * B / T ^ 3 := by
  have hε := eps_pos hθ'
  set K₁ : ℕ := ⌈(4 * (s : ℝ) + 5) / (2 * eps θ)⌉₊ with hK₁
  have hK₁' : 4 * (s : ℝ) + 5 ≤ 2 * eps θ * K₁ := by
    have h := Nat.le_ceil ((4 * (s : ℝ) + 5) / (2 * eps θ))
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  obtain ⟨CK, hCK, hdec⟩ := hH.decay' (K₁ + (2 * s + 2))
  obtain ⟨C', hC', htd⟩ := DB.tsum_decay_le s
  have hpi := Real.pi_gt_three
  refine ⟨CK * C', 2 * π, by positivity, by linarith, ?_⟩
  intro T hT g₀ B b hg₀ hB hb hsupp r q ψ hr hq hgrq
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hg1 : (1 : ℝ) ≤ g₀ := by exact_mod_cast hg₀
  have hq0 : (0 : ℝ) < q := by linarith
  have hr0 : (0 : ℝ) < r := by linarith
  have hg0 : (0 : ℝ) < g₀ := by linarith
  have hgrq' : (g₀ : ℝ) * r * q ≤ 2 * T ^ θ := by exact_mod_cast hgrq
  have hqr1 : (1 : ℝ) ≤ q * r := by nlinarith
  have hTθ : T ^ θ ≤ T := by
    calc T ^ θ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
      _ = T := Real.rpow_one T
  set c : ℝ := 2 * π / (q * r * T) with hc
  have hc0 : 0 < c := by positivity
  set X : ℝ := q * r * T / (2 * π) with hX
  have hX1 : 1 ≤ X := by
    rw [hX, le_div_iff₀ (by positivity)]
    nlinarith
  have hX0 : 0 < X := by linarith
  have hcX : ∀ m : ℕ, c * m = m / X := by
    intro m; rw [hc, hX]; field_simp
  set D : ℝ := T ^ (2 * eps θ) with hD
  have hD1 : 1 ≤ D := Real.one_le_rpow hT1 (by positivity)
  have hD0 : 0 < D := by linarith
  have hXT : X ≤ T ^ 2 := by
    rw [hX, div_le_iff₀ (by positivity)]
    have h1 : (q : ℝ) * r ≤ g₀ * r * q := by nlinarith
    have h2 : (q : ℝ) * r ≤ 2 * T := by linarith
    have h3 : (q : ℝ) * r * T ≤ 2 * T * T := mul_le_mul_of_nonneg_right h2 hT0.le
    nlinarith [sq_nonneg T]

  have hpt : ∀ m : ℕ, |b m| * |H (c * m)|
      ≤ CK / D ^ K₁ * (|b m| / (1 + m / X) ^ (2 * s + 2)) := by
    intro m
    by_cases hbm : b m = 0
    · simp [hbm]
    have hm : X0 θ T / g₀ < m := by
      by_contra h
      exact hbm (hsupp m (not_lt.mp h))
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hcm : D ≤ 1 + c * m := by
      have h1 : D * (q * r * T) * g₀ ≤ 2 * X0 θ T := by
        rw [X0_eq hT0]
        have := mul_le_mul_of_nonneg_left hgrq' (mul_pos hD0 hT0).le
        nlinarith
      have h2 : X0 θ T < m * g₀ := (div_lt_iff₀ hg0).mp hm
      have h3 : D * (q * r * T) * g₀ < 2 * π * m * g₀ := by
        have : (0 : ℝ) ≤ m * g₀ := by positivity
        nlinarith
      have h4 : D * (q * r * T) < 2 * π * m := lt_of_mul_lt_mul_right h3 hg0.le
      have h5 : D < c * m := by
        rw [hc, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
        exact h4
      linarith
    have hcm0 : 0 ≤ c * m := by positivity
    have h1 := hdec (c * m) hcm0
    have h6 : CK / (1 + c * m) ^ (K₁ + (2 * s + 2))
        ≤ CK / D ^ K₁ * (1 / (1 + m / X) ^ (2 * s + 2)) := by
      rw [pow_add, hcX, div_mul_div_comm, mul_one]
      refine div_le_div_of_nonneg_left hCK.le (by positivity) ?_
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD0.le ?_ _) (by positivity)
      rw [← hcX]; exact hcm
    calc |b m| * |H (c * m)| ≤ |b m| * (CK / D ^ K₁ * (1 / (1 + m / X) ^ (2 * s + 2))) :=
          mul_le_mul_of_nonneg_left (le_trans h1 h6) (abs_nonneg _)
      _ = _ := by ring
  have hsum_g : Summable (fun m : ℕ => |b m| / (1 + m / X) ^ (2 * s + 2)) := by
    have h0 := hb.summable_decay (c := 1 / X) (by positivity)
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) h0
    have e : 1 + 1 / X * m = 1 + m / X := by ring
    rw [e]
    have h1 : (1 : ℝ) ≤ 1 + m / X := by
      have : (0 : ℝ) ≤ m / X := by positivity
      linarith
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (pow_le_pow_right₀ h1 (by omega))
  have hsumL : Summable (fun m : ℕ => |b m| * |H (c * m)|) :=
    Summable.of_nonneg_of_le (fun m => by positivity) hpt (hsum_g.mul_left _)
  have h2 : ∑' m : ℕ, |b m| * |H (c * m)|
      ≤ CK / D ^ K₁ * ∑' m : ℕ, |b m| / (1 + m / X) ^ (2 * s + 2) := by
    rw [← tsum_mul_left]
    exact hsumL.tsum_le_tsum hpt (hsum_g.mul_left _)
  have h3 := htd B b hB hb X hX1
  have hlogX : 1 + Real.log X ≤ X := by
    have h := Real.add_one_le_exp (Real.log X)
    rw [Real.exp_log hX0] at h
    linarith
  have hlog0 : 0 ≤ 1 + Real.log X := by
    have := Real.log_nonneg hX1
    linarith
  have h4 : X * (1 + Real.log X) ^ (2 * s) ≤ T ^ (4 * s + 2) := by
    calc X * (1 + Real.log X) ^ (2 * s) ≤ X * X ^ (2 * s) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog0 hlogX _) hX0.le
      _ = X ^ (2 * s + 1) := by ring
      _ ≤ (T ^ 2) ^ (2 * s + 1) := pow_le_pow_left₀ hX0.le hXT _
      _ = T ^ (4 * s + 2) := by rw [← pow_mul]; ring_nf
  have h5 : T ^ (4 * s + 5) ≤ D ^ K₁ := by
    rw [hD, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by push_cast; linarith)
  have hT5 : (0 : ℝ) < T ^ (4 * s + 5) := by positivity
  calc ‖TW0 H b c ψ‖ ≤ ∑' m : ℕ, |b m| * |H (c * m)| := norm_TW0_le hH hb hc0 ψ
    _ ≤ CK / D ^ K₁ * ∑' m : ℕ, |b m| / (1 + m / X) ^ (2 * s + 2) := h2
    _ ≤ CK / D ^ K₁ * (C' * B * X * (1 + Real.log X) ^ (2 * s)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ CK / T ^ (4 * s + 5) * (C' * B * T ^ (4 * s + 2)) := by
        refine mul_le_mul (div_le_div_of_nonneg_left hCK.le hT5 h5) ?_ (by positivity)
          (by positivity)
        have := mul_le_mul_of_nonneg_left h4 (mul_nonneg hC'.le hB)
        linarith
    _ = CK * C' * B / T ^ 3 := by
        have e : T ^ (4 * s + 5) = T ^ (4 * s + 2) * T ^ 3 := by rw [← pow_add]
        rw [e]
        field_simp

theorem P0_sum_le {H : ℝ → ℝ} (hH : Adm H) {ι : Type*} (S : Finset ι) (b : ι → ℕ → ℝ)
    (hb : ∀ i ∈ S, ∃ (s : ℕ) (B : ℝ), DB s B (b i)) {r : ℕ} {T : ℝ} (hr : 1 ≤ r) (hT : 0 < T)
    (Q : ℕ) :
    P0 H (fun m => ∑ i ∈ S, b i m) r T Q ≤ ∑ i ∈ S, P0 H (b i) r T Q := by
  classical
  unfold P0
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun q hq => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ψ _ => ?_) (by positivity)
  rw [Finset.mem_Ioc] at hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  rw [TW0_sum hH S b hb (by positivity) ψ]
  exact norm_sum_le _ _

theorem dconv_sum_sum {ι κ : Type*} (S : Finset ι) (S' : Finset κ) (a : ι → ℕ → ℝ)
    (b : κ → ℕ → ℝ) :
    dconv (fun n => ∑ i ∈ S, a i n) (fun n => ∑ j ∈ S', b j n)
      = fun m => ∑ p ∈ S ×ˢ S', dconv (a p.1) (b p.2) m := by
  funext m
  simp only [dconv]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_mul_sum, Finset.sum_product]

def dy (a : ℕ → ℝ) (j : ℕ) (n : ℕ) : ℝ := if 2 ^ j ≤ n ∧ n < 2 ^ (j + 1) then a n else 0

theorem dy_ne_zero {a : ℕ → ℝ} {j m : ℕ} (h : dy a j m ≠ 0) : 2 ^ j ≤ m ∧ m < 2 * 2 ^ j := by
  unfold dy at h
  split_ifs at h with h1
  · rw [pow_succ] at h1; omega
  · exact absurd rfl h

theorem DB_dy {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (ha : DB s B a) (hB : 0 ≤ B) (j : ℕ) :
    DB s B (dy a j) := by
  intro n
  unfold dy
  split_ifs
  · exact ha n
  · rw [abs_zero]
    have h2 : 0 ≤ 1 + Real.log n := by
      have := Real.log_natCast_nonneg n
      linarith
    exact mul_nonneg (mul_nonneg hB (pow_nonneg h2 s)) (dtau_nonneg s n)

theorem sqrt_sum_dy_le {s : ℕ} {B : ℝ} {a : ℕ → ℝ} (ha : DB s B a) (hB : 0 ≤ B) {A T : ℝ}
    (hsupp : SuppLe A a) (hAT : A ≤ T) (hT : Real.exp 1 ≤ T) (j : ℕ) :
    Real.sqrt (∑ m ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j), dy a j m ^ 2)
      ≤ if (2 : ℝ) ^ j ≤ A then
          2 * B * (3 * Real.log T) ^ (2 * s + s * s) * Real.sqrt ((2 : ℝ) ^ j) else 0 := by
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos 1) hT
  have hL : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hT
  split_ifs with h
  · have h1 := (DB_dy ha hB j).sum_sq_le hB (2 * 2 ^ j)
    have hsub : Finset.Ico (2 ^ j) (2 * 2 ^ j) ⊆ Finset.Icc 1 (2 * 2 ^ j) := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      rw [Finset.mem_Icc]
      have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      omega
    have h2 : ∑ m ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j), dy a j m ^ 2
        ≤ ∑ m ∈ Finset.Icc 1 (2 * 2 ^ j), dy a j m ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    have hp : (0 : ℝ) < 2 ^ j := by positivity
    have hlog : 1 + Real.log ((2 * 2 ^ j : ℕ) : ℝ) ≤ 3 * Real.log T := by
      push_cast
      rw [Real.log_mul (by norm_num) hp.ne']
      have h3 : Real.log ((2 : ℝ) ^ j) ≤ Real.log T := Real.log_le_log hp (le_trans h hAT)
      have h4 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
      linarith
    have hlog0 : 0 ≤ 1 + Real.log ((2 * 2 ^ j : ℕ) : ℝ) := by
      have := Real.log_natCast_nonneg (2 * 2 ^ j)
      linarith
    have h3L : 1 ≤ 3 * Real.log T := by linarith
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, le_trans h2 (le_trans h1 ?_)⟩
    have h5 : (1 + Real.log ((2 * 2 ^ j : ℕ) : ℝ)) ^ (2 * s + s * s)
        ≤ ((3 * Real.log T) ^ (2 * s + s * s)) ^ 2 := by
      calc (1 + Real.log ((2 * 2 ^ j : ℕ) : ℝ)) ^ (2 * s + s * s)
          ≤ (3 * Real.log T) ^ (2 * s + s * s) := pow_le_pow_left₀ hlog0 hlog _
        _ ≤ ((3 * Real.log T) ^ (2 * s + s * s)) ^ 2 :=
            le_self_pow₀ (one_le_pow₀ h3L) (by norm_num)
    have h6 : B ^ 2 * ((2 * 2 ^ j : ℕ) : ℝ) * (1 + Real.log ((2 * 2 ^ j : ℕ) : ℝ)) ^ (2 * s + s * s)
        ≤ B ^ 2 * ((2 * 2 ^ j : ℕ) : ℝ) * ((3 * Real.log T) ^ (2 * s + s * s)) ^ 2 :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    have e : (2 * B * (3 * Real.log T) ^ (2 * s + s * s) * Real.sqrt ((2 : ℝ) ^ j)) ^ 2
        = B ^ 2 * (4 * 2 ^ j) * ((3 * Real.log T) ^ (2 * s + s * s)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hp.le]; ring
    rw [e]
    refine le_trans h6 ?_
    push_cast
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg B)) (sq_nonneg _)
    linarith
  · have h0 : ∑ m ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j), dy a j m ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_Ico] at hm
      have hm' : A < (m : ℝ) := by
        rw [not_le] at h
        have : ((2 ^ j : ℕ) : ℝ) ≤ m := by exact_mod_cast hm.1
        push_cast at this
        linarith
      unfold dy
      rw [hsupp m hm']
      simp
    rw [h0, Real.sqrt_zero]

theorem typeII_arith {θ : ℝ} (hθ' : θ < 1 / 2) {T : ℝ} (hT : 1 ≤ T) {r Q : ℕ} (hr : 1 ≤ r)
    (hQ : 1 ≤ Q) (hQT : (Q : ℝ) ≤ T ^ θ) :
    (Q : ℝ) * r * T + Q * Real.sqrt ((Q : ℝ) * r * T * A0 θ T)
        + (Q : ℝ) ^ 2 * Real.sqrt ((Q : ℝ) * r * T)
      ≤ 2 * (r * T * (Q + (Q : ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ))) := by
  have hε := eps_pos hθ'
  have hT0 : 0 < T := by linarith
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hr0 : (0 : ℝ) < r := by linarith
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = T ^ (1 - eps θ) := ⟨_, rfl⟩
  have hW0 : 0 < W := by rw [hW]; exact Real.rpow_pos_of_pos hT0 _
  have hWe : W = T * T ^ (-eps θ) := by
    rw [hW, sub_eq_add_neg, Real.rpow_add hT0, Real.rpow_one]
  have hQ32 : (Q : ℝ) ^ (3 / 2 : ℝ) = Q * Real.sqrt Q := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hQ0,
      Real.rpow_one]
  have h1 : T * A0 θ T ≤ W ^ 2 := by
    unfold A0
    rw [hW, ← Real.rpow_natCast (T ^ (1 - eps θ)) 2, ← Real.rpow_mul hT0.le]
    nth_rewrite 1 [← Real.rpow_one T]
    rw [← Real.rpow_add hT0]
    exact Real.rpow_le_rpow_of_exponent_le hT (by push_cast; linarith)
  have h2 : (Q : ℝ) * Real.sqrt T ≤ W := by
    calc (Q : ℝ) * Real.sqrt T ≤ T ^ θ * Real.sqrt T :=
          mul_le_mul_of_nonneg_right hQT (Real.sqrt_nonneg _)
      _ = T ^ (θ + 1 / 2) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hT0]
      _ ≤ W := by
          rw [hW]
          exact Real.rpow_le_rpow_of_exponent_le hT (by unfold eps at *; linarith)
  have h3 : Real.sqrt ((Q : ℝ) * r * T * A0 θ T) ≤ Real.sqrt Q * (r * W) := by
    have h : (Q : ℝ) * r * T * A0 θ T ≤ Q * (r * W) ^ 2 := by
      have h := mul_le_mul_of_nonneg_left h1 (mul_pos hQ0 hr0).le
      have h' : (Q : ℝ) * r * W ^ 2 ≤ Q * (r * r) * W ^ 2 := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hQ0.le) (sq_nonneg _)
        nlinarith
      nlinarith
    calc Real.sqrt ((Q : ℝ) * r * T * A0 θ T) ≤ Real.sqrt (Q * (r * W) ^ 2) :=
          Real.sqrt_le_sqrt h
      _ = Real.sqrt Q * (r * W) := by
          rw [Real.sqrt_mul hQ0.le, Real.sqrt_sq (by positivity)]
  have h4 : Real.sqrt ((Q : ℝ) * r * T) ≤ Real.sqrt Q * (r * Real.sqrt T) := by
    have h : (Q : ℝ) * r * T ≤ Q * (r * Real.sqrt T) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hT0.le]
      have h' : (Q : ℝ) * r * T ≤ Q * (r * r) * T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith) hQ0.le) hT0.le
      nlinarith
    calc Real.sqrt ((Q : ℝ) * r * T) ≤ Real.sqrt (Q * (r * Real.sqrt T) ^ 2) :=
          Real.sqrt_le_sqrt h
      _ = Real.sqrt Q * (r * Real.sqrt T) := by
          rw [Real.sqrt_mul hQ0.le, Real.sqrt_sq (by positivity)]
  rw [hQ32]
  have h5 : (Q : ℝ) * Real.sqrt ((Q : ℝ) * r * T * A0 θ T) ≤ Q * Real.sqrt Q * r * W := by
    have := mul_le_mul_of_nonneg_left h3 hQ0.le
    linarith
  have h6 : (Q : ℝ) ^ 2 * Real.sqrt ((Q : ℝ) * r * T) ≤ Q * Real.sqrt Q * r * W := by
    calc (Q : ℝ) ^ 2 * Real.sqrt ((Q : ℝ) * r * T)
        ≤ (Q : ℝ) ^ 2 * (Real.sqrt Q * (r * Real.sqrt T)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = Q * Real.sqrt Q * r * (Q * Real.sqrt T) := by ring
      _ ≤ Q * Real.sqrt Q * r * W := mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [hWe] at h5 h6
  have h7 : 0 ≤ (Q : ℝ) * r * T := by positivity
  linarith

theorem box_combine {C₁ mn sq Sa Sb Ra Rb : ℝ} {pa pb : Prop} [Decidable pa] [Decidable pb]
    (hC₁ : 0 ≤ C₁) (hmn : 0 ≤ mn) (hsq : 0 ≤ sq) (hSa0 : 0 ≤ Sa) (hSb0 : 0 ≤ Sb) (hRa : 0 ≤ Ra)
    (ha : Sa ≤ if pa then Ra else 0) (hb : Sb ≤ if pb then Rb else 0) :
    C₁ * mn * sq * Sa * Sb ≤ if pa ∧ pb then C₁ * mn * sq * Ra * Rb else 0 := by
  by_cases h1 : pa
  · by_cases h2 : pb
    · rw [if_pos ⟨h1, h2⟩]
      rw [if_pos h1] at ha
      rw [if_pos h2] at hb
      exact mul_le_mul (mul_le_mul_of_nonneg_left ha (by positivity)) hb hSb0 (by positivity)
    · rw [if_neg (fun h => h2 h.2)]
      rw [if_neg h2] at hb
      rw [le_antisymm hb hSb0, mul_zero]
  · rw [if_neg (fun h => h1 h.1)]
    rw [if_neg h1] at ha
    rw [le_antisymm ha hSa0, mul_zero, zero_mul]

theorem suppGt_mono {X Y : ℝ} {a : ℕ → ℝ} (ha : SuppGt X a) (h : Y ≤ X) : SuppGt Y a :=
  fun n hn => ha n (le_trans hn h)

theorem SuppGt_cut {X : ℝ} {a : ℕ → ℝ} (ha : SuppGt X a) (Y : ℝ) : SuppGt X (cut Y a) := by
  intro n hn
  unfold cut
  split_ifs
  · exact ha n hn
  · rfl

theorem LCB_add {θ : ℝ} {H : ℝ → ℝ} (hH : Adm H) {T : ℝ} (hT : 0 < T) {g₀ : ℕ}
    {b₁ b₂ : ℕ → ℝ} {K₁ K₂ : ℝ} (hb₁ : ∃ (s : ℕ) (B : ℝ), DB s B b₁)
    (hb₂ : ∃ (s : ℕ) (B : ℝ), DB s B b₂) (h₁ : LCB θ H T g₀ b₁ K₁) (h₂ : LCB θ H T g₀ b₂ K₂) :
    LCB θ H T g₀ (fun m => b₁ m + b₂ m) (K₁ + K₂) := by
  have h := LCB.sum (θ := θ) hH hT (g₀ := g₀) (Finset.univ : Finset (Fin 2))
    (fun i => if i = 0 then b₁ else b₂) (fun i => if i = 0 then K₁ else K₂)
    (by intro i _; fin_cases i <;> simpa) (by intro i _; fin_cases i <;> simpa)
  simpa [Fin.sum_univ_two] using h

theorem X0_le_A0_mul_sqrt {θ T : ℝ} (hθ' : θ < 1 / 2) (hT : 1 ≤ T) :
    X0 θ T ≤ A0 θ T * Real.sqrt T := by
  have hT0 : 0 < T := by linarith
  unfold X0 A0
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hT0]
  exact Real.rpow_le_rpow_of_exponent_le hT (by unfold eps; linarith)

end BHB.Arith.T2
end
end Src_BHB_Arith_TypeIIAux1

section Src_BHB_Arith_TypeII

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real

noncomputable section

namespace BHB.Arith

open scoped Classical in

theorem mellin_bilinear (H : ℝ → ℝ) (hH : Adm H) : ∃ C : ℝ, 0 < C ∧
    ∀ (Q M₁ N₁ M₂ N₂ : ℕ) (α β : ℕ → ℂ) (c : ℕ → ℝ) (c₁ : ℝ), 0 < c₁ →
      (∀ q ∈ Finset.Icc 1 Q, c₁ ≤ c q) →
      ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.IsPrimitive),
          ‖∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ∑ n ∈ Finset.Ioc M₂ (M₂ + N₂),
            α m * β n * ψ (m : ZMod q) * ψ (n : ZMod q) * (H (c q * m * n) : ℂ)‖
      ≤ C * min 1 (1 / (c₁ * (M₁ + 1) * (M₂ + 1)) ^ 2)
          * Real.sqrt ((π * N₁ + (Q : ℝ) ^ 2) * (π * N₂ + (Q : ℝ) ^ 2))
          * Real.sqrt (∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ‖α m‖ ^ 2)
          * Real.sqrt (∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), ‖β n‖ ^ 2) := by
  obtain ⟨G₀, hG₀, hrep₀⟩ := hH.mellin0
  obtain ⟨G₂, hG₂, hrep₂⟩ := hH.mellin2
  have hI₀ : 0 ≤ ∫ t, ‖G₀ t‖ := integral_nonneg fun t => norm_nonneg _
  have hI₂ : 0 ≤ ∫ t, ‖G₂ t‖ := integral_nonneg fun t => norm_nonneg _
  refine ⟨max (∫ t, ‖G₀ t‖) (∫ t, ‖G₂ t‖) + 1,
    lt_of_lt_of_le one_pos (le_add_of_nonneg_left (le_max_of_le_left hI₀)), ?_⟩
  intro Q M₁ N₁ M₂ N₂ α β c c₁ hc₁ hc
  have hcq : ∀ q ∈ Finset.Icc 1 Q, 0 < c q := fun q hq => lt_of_lt_of_le hc₁ (hc q hq)
  set LS : ℝ := Real.sqrt ((π * N₁ + (Q : ℝ) ^ 2) * (π * N₂ + (Q : ℝ) ^ 2)) with hLS
  set Sa : ℝ := Real.sqrt (∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ‖α m‖ ^ 2) with hSa
  set Sb : ℝ := Real.sqrt (∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), ‖β n‖ ^ 2) with hSb
  have hLS0 : 0 ≤ LS := Real.sqrt_nonneg _
  have hSa0 : 0 ≤ Sa := Real.sqrt_nonneg _
  have hSb0 : 0 ≤ Sb := Real.sqrt_nonneg _
  set C : ℝ := max (∫ t, ‖G₀ t‖) (∫ t, ‖G₂ t‖) + 1 with hC
  have hC0 : (∫ t, ‖G₀ t‖) ≤ C := le_trans (le_max_left _ _) (le_add_of_nonneg_right zero_le_one)
  have hC2 : (∫ t, ‖G₂ t‖) ≤ C := le_trans (le_max_right _ _) (le_add_of_nonneg_right zero_le_one)
  obtain ⟨Sf, hSf⟩ : ∃ Sf : (q : ℕ) → DirichletCharacter ℂ q → ℝ, ∀ q ψ, Sf q ψ
      = ‖∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ∑ n ∈ Finset.Ioc M₂ (M₂ + N₂),
          α m * β n * ψ (m : ZMod q) * ψ (n : ZMod q) * (H (c q * m * n) : ℂ)‖ :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨Zf, hZf⟩ : ∃ Zf : (q : ℕ) → DirichletCharacter ℂ q → ℝ, ∀ q ψ, Zf q ψ
      = ‖∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ∑ n ∈ Finset.Ioc M₂ (M₂ + N₂),
          α m / (m : ℂ) ^ 2 * (β n / (n : ℂ) ^ 2) * ψ (m : ZMod q) * ψ (n : ZMod q)
            * ((((c q * m * n) ^ 2 * H (c q * m * n) : ℝ)) : ℂ)‖ :=
    ⟨_, fun _ _ => rfl⟩

  have hA := T2.mellin_core hG₀ (fun x => (H x : ℂ)) hrep₀ Q M₁ N₁ M₂ N₂ α β c hcq

  have hB := T2.mellin_core hG₂ (fun x => ((x ^ 2 * H x : ℝ) : ℂ)) hrep₂ Q M₁ N₁ M₂ N₂
    (fun m => α m / (m : ℂ) ^ 2) (fun n => β n / (n : ℂ) ^ 2) c hcq
  simp only [← hSf] at hA ⊢
  simp only [← hZf] at hB
  rw [← hLS, ← hSa] at hA
  rw [← hLS] at hB
  have key : ∀ q ∈ Finset.Icc 1 Q, ∀ ψ : DirichletCharacter ℂ q,
      Sf q ψ ≤ 1 / c₁ ^ 2 * Zf q ψ := by
    intro q hq ψ
    have hq0 := hcq q hq
    have e : ∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ∑ n ∈ Finset.Ioc M₂ (M₂ + N₂),
            α m * β n * ψ (m : ZMod q) * ψ (n : ZMod q) * (H (c q * m * n) : ℂ)
        = ((1 / c q ^ 2 : ℝ) : ℂ) * ∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ∑ n ∈ Finset.Ioc M₂ (M₂ + N₂),
            α m / (m : ℂ) ^ 2 * (β n / (n : ℂ) ^ 2) * ψ (m : ZMod q) * ψ (n : ZMod q)
              * ((((c q * m * n) ^ 2 * H (c q * m * n) : ℝ)) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hm0 : (m : ℂ) ≠ 0 := by
        rw [Finset.mem_Ioc] at hm; exact_mod_cast (by omega : m ≠ 0)
      have hn0 : (n : ℂ) ≠ 0 := by
        rw [Finset.mem_Ioc] at hn; exact_mod_cast (by omega : n ≠ 0)
      have hc0 : ((c q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
      push_cast
      field_simp
    rw [hSf, hZf, e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (pow_pos hc₁ 2) (pow_le_pow_left₀ hc₁.le (hc q hq) 2))
      (norm_nonneg _)
  have hB' : ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.IsPrimitive),
          Sf q ψ
      ≤ 1 / c₁ ^ 2 * ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.IsPrimitive),
          Zf q ψ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    have hw : (0 : ℝ) ≤ (q : ℝ) / (Nat.totient q : ℝ) := by positivity
    calc ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.IsPrimitive),
            Sf q ψ
        ≤ ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.IsPrimitive),
            1 / c₁ ^ 2 * Zf q ψ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ψ _ => key q hq ψ) hw
      _ = _ := by rw [← Finset.mul_sum]; ring
  have hSa' := T2.sqrt_sum_div_le (Finset.Ioc M₁ (M₁ + N₁)) α M₁
    (fun m hm => by rw [Finset.mem_Ioc] at hm; omega)
  have hSb' := T2.sqrt_sum_div_le (Finset.Ioc M₂ (M₂ + N₂)) β M₂
    (fun m hm => by rw [Finset.mem_Ioc] at hm; omega)
  rw [← hSa] at hSa'
  rw [← hSb] at hSb'
  have hx : 1 / (c₁ * ((M₁ : ℝ) + 1) * ((M₂ : ℝ) + 1)) ^ 2
      = 1 / c₁ ^ 2 * (1 / ((M₁ : ℝ) + 1) ^ 2) * (1 / ((M₂ : ℝ) + 1) ^ 2) := by
    rw [mul_pow, mul_pow]; field_simp
  have hB2 : ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.IsPrimitive),
          Sf q ψ
      ≤ C * (1 / (c₁ * ((M₁ : ℝ) + 1) * ((M₂ : ℝ) + 1)) ^ 2) * LS * Sa * Sb := by
    refine le_trans hB' ?_
    have h3 : (∫ t, ‖G₂ t‖) * (LS
          * Real.sqrt (∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ‖α m / (m : ℂ) ^ 2‖ ^ 2)
          * Real.sqrt (∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), ‖β n / (n : ℂ) ^ 2‖ ^ 2))
        ≤ C * (LS * (1 / ((M₁ : ℝ) + 1) ^ 2 * Sa) * (1 / ((M₂ : ℝ) + 1) ^ 2 * Sb)) := by
      refine mul_le_mul hC2 ?_ (by positivity) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hSa' hLS0) hSb' (Real.sqrt_nonneg _)
        (by positivity)
    have h4 := mul_le_mul_of_nonneg_left (le_trans hB h3) (by positivity : (0 : ℝ) ≤ 1 / c₁ ^ 2)
    refine le_trans h4 (le_of_eq ?_)
    rw [hx]; ring
  have hA2 : ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.IsPrimitive),
          Sf q ψ
      ≤ C * 1 * LS * Sa * Sb := by
    refine le_trans hA (le_trans (mul_le_mul_of_nonneg_right hC0 (by positivity)) (le_of_eq ?_))
    ring
  rcases le_total 1 (1 / (c₁ * ((M₁ : ℝ) + 1) * ((M₂ : ℝ) + 1)) ^ 2) with h | h
  · rw [min_eq_left h]; exact hA2
  · rw [min_eq_right h]; exact hB2

theorem P0_box_le (H : ℝ → ℝ) (hH : Adm H) : ∃ C : ℝ, 0 < C ∧
    ∀ (T : ℝ) (r Q M N : ℕ) (α β : ℕ → ℝ), 0 < T → 1 ≤ r → 1 ≤ Q → 1 ≤ M → 1 ≤ N →
      (∀ m, α m ≠ 0 → M ≤ m ∧ m < 2 * M) → (∀ n, β n ≠ 0 → N ≤ n ∧ n < 2 * N) →
      P0 H (dconv α β) r T Q
        ≤ C * min 1 (((Q : ℝ) * r * T / ((M : ℝ) * N)) ^ 2)
          * Real.sqrt (((M : ℝ) + (Q : ℝ) ^ 2) * ((N : ℝ) + (Q : ℝ) ^ 2))
          * Real.sqrt (∑ m ∈ Finset.Ico M (2 * M), α m ^ 2)
          * Real.sqrt (∑ n ∈ Finset.Ico N (2 * N), β n ^ 2) := by
  classical
  obtain ⟨C₀, hC₀, hmb⟩ := mellin_bilinear H hH
  refine ⟨4 * C₀, by positivity, ?_⟩
  intro T r Q M N α β hT hr hQ hM hN hα hβ
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hc₁ : 0 < π / (Q * r * T) := by positivity
  have hcq : ∀ q ∈ Finset.Icc 1 (2 * Q), π / (Q * r * T) ≤ 2 * π / ((q : ℝ) * r * T) := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.1
    have hq2 : (q : ℝ) ≤ 2 * Q := by exact_mod_cast hq.2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (q : ℝ) * r * T ≤ 2 * Q * r * T := by
      have := mul_le_mul_of_nonneg_right hq2 (mul_pos hr0 hT).le
      nlinarith
    nlinarith [Real.pi_pos]
  have h := hmb (2 * Q) (M - 1) M (N - 1) N (fun m => (α m : ℂ)) (fun n => (β n : ℂ))
    (fun q => 2 * π / ((q : ℝ) * r * T)) (π / (Q * r * T)) hc₁ hcq
  have hI1 : Finset.Ioc (M - 1) (M - 1 + M) = Finset.Ico M (2 * M) := by
    ext m; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
  have hI2 : Finset.Ioc (N - 1) (N - 1 + N) = Finset.Ico N (2 * N) := by
    ext m; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
  have hP : P0 H (dconv α β) r T Q ≤ ∑ q ∈ Finset.Icc 1 (2 * Q), ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.IsPrimitive),
          ‖∑ m ∈ Finset.Ioc (M - 1) (M - 1 + M), ∑ n ∈ Finset.Ioc (N - 1) (N - 1 + N),
            (α m : ℂ) * (β n : ℂ) * ψ (m : ZMod q) * ψ (n : ZMod q)
              * (H (2 * π / ((q : ℝ) * r * T) * m * n) : ℂ)‖ := by
    unfold P0
    have hsub : Finset.Ioc Q (2 * Q) ⊆ Finset.Icc 1 (2 * Q) := by
      intro q hq; rw [Finset.mem_Ioc] at hq; rw [Finset.mem_Icc]; omega
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => ?_)
    · refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.mem_Ioc] at hq
      have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
      congr 1
      refine Finset.sum_congr rfl fun ψ _ => ?_
      rw [T2.TW0_box hH hM hN hα hβ (by positivity) ψ]
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun ψ _ => norm_nonneg _)
  refine le_trans hP (le_trans h ?_)
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, hI1, hI2]
  have hc1 : (((M - 1 : ℕ) : ℝ) + 1) = M := by
    rw [Nat.cast_sub hM]; simp
  have hc2 : (((N - 1 : ℕ) : ℝ) + 1) = N := by
    rw [Nat.cast_sub hN]; simp
  rw [hc1, hc2]
  set Sa : ℝ := Real.sqrt (∑ m ∈ Finset.Ico M (2 * M), α m ^ 2) with hSa
  set Sb : ℝ := Real.sqrt (∑ n ∈ Finset.Ico N (2 * N), β n ^ 2) with hSb
  have hSa0 : 0 ≤ Sa := Real.sqrt_nonneg _
  have hSb0 : 0 ≤ Sb := Real.sqrt_nonneg _
  have hmin : min 1 (1 / (π / (Q * r * T) * M * N) ^ 2)
      ≤ min 1 (((Q : ℝ) * r * T / ((M : ℝ) * N)) ^ 2) := by
    refine min_le_min_left _ ?_
    rw [one_div, ← inv_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : (3 : ℝ) < π := Real.pi_gt_three
    have e : (Q : ℝ) * r * T * (π / (Q * r * T) * M * N) = π * (M * N) := by
      field_simp
    rw [e]
    nlinarith [mul_pos hM0 hN0]
  have hmin0 : 0 ≤ min 1 (1 / (π / (Q * r * T) * M * N) ^ 2) := le_min zero_le_one (by positivity)
  have hsq : Real.sqrt ((π * M + ((2 * Q : ℕ) : ℝ) ^ 2) * (π * N + ((2 * Q : ℕ) : ℝ) ^ 2))
      ≤ 4 * Real.sqrt (((M : ℝ) + (Q : ℝ) ^ 2) * ((N : ℝ) + (Q : ℝ) ^ 2)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h4 : π ≤ 4 := Real.pi_le_four
    push_cast
    have e1 : π * M + (2 * (Q : ℝ)) ^ 2 ≤ 4 * ((M : ℝ) + (Q : ℝ) ^ 2) := by nlinarith
    have e2 : π * N + (2 * (Q : ℝ)) ^ 2 ≤ 4 * ((N : ℝ) + (Q : ℝ) ^ 2) := by nlinarith
    have := mul_le_mul e1 e2 (by positivity) (by positivity)
    nlinarith
  calc C₀ * min 1 (1 / (π / (Q * r * T) * M * N) ^ 2)
        * Real.sqrt ((π * M + ((2 * Q : ℕ) : ℝ) ^ 2) * (π * N + ((2 * Q : ℕ) : ℝ) ^ 2)) * Sa * Sb
      ≤ C₀ * min 1 (((Q : ℝ) * r * T / ((M : ℝ) * N)) ^ 2)
        * (4 * Real.sqrt (((M : ℝ) + (Q : ℝ) ^ 2) * ((N : ℝ) + (Q : ℝ) ^ 2))) * Sa * Sb := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hSa0) hSb0
        exact mul_le_mul (mul_le_mul_of_nonneg_left hmin hC₀.le) hsq (Real.sqrt_nonneg _)
          (mul_nonneg hC₀.le (le_min zero_le_one (sq_nonneg _)))
    _ = _ := by ring

theorem dyadic_decomp (a : ℕ → ℝ) (ha : a 0 = 0) {J : ℕ} (hJ : ∀ n : ℕ, 2 ^ J ≤ n → a n = 0) :
    a = fun n => ∑ j ∈ Finset.range J, (if 2 ^ j ≤ n ∧ n < 2 ^ (j + 1) then a n else 0) := by
  funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [ha]; symm; exact Finset.sum_eq_zero fun j _ => by simp
  by_cases hnJ : 2 ^ J ≤ n
  · rw [hJ n hnJ]; symm; exact Finset.sum_eq_zero fun j _ => by simp
  · rw [not_le] at hnJ
    have hlog : Nat.log 2 n < J := Nat.log_lt_of_lt_pow hn.ne' hnJ
    rw [Finset.sum_eq_single (Nat.log 2 n)]
    · rw [if_pos ⟨Nat.pow_log_le_self 2 hn.ne', Nat.lt_pow_succ_log_self (by norm_num) n⟩]
    · intro j _ hj
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hj (Nat.log_eq_of_pow_le_of_lt_pow h1 h2).symm
    · intro h; exact absurd (Finset.mem_range.mpr hlog) h

theorem box_sum_le : ∃ C : ℝ, 0 < C ∧ ∀ (J Q : ℕ) (X A : ℝ), 1 ≤ X → 1 ≤ A → 1 ≤ Q →
    ∑ a ∈ Finset.range J, ∑ b ∈ Finset.range J,
      (if (2 : ℝ) ^ a ≤ A ∧ (2 : ℝ) ^ b ≤ A then
        min 1 ((X / ((2 : ℝ) ^ a * 2 ^ b)) ^ 2)
          * Real.sqrt (((2 : ℝ) ^ a + (Q : ℝ) ^ 2) * ((2 : ℝ) ^ b + (Q : ℝ) ^ 2))
          * Real.sqrt ((2 : ℝ) ^ a * 2 ^ b) else 0)
      ≤ C * (J : ℝ) ^ 2 * (X + Q * Real.sqrt (X * A) + (Q : ℝ) ^ 2 * Real.sqrt X) := by
  refine ⟨2, by norm_num, ?_⟩
  intro J Q X A hX hA hQ
  have hE : 0 ≤ X + Q * Real.sqrt (X * A) + (Q : ℝ) ^ 2 * Real.sqrt X := by positivity
  have hterm : ∀ a b : ℕ,
      (if (2 : ℝ) ^ a ≤ A ∧ (2 : ℝ) ^ b ≤ A then
        min 1 ((X / ((2 : ℝ) ^ a * 2 ^ b)) ^ 2)
          * Real.sqrt (((2 : ℝ) ^ a + (Q : ℝ) ^ 2) * ((2 : ℝ) ^ b + (Q : ℝ) ^ 2))
          * Real.sqrt ((2 : ℝ) ^ a * 2 ^ b) else 0)
      ≤ 2 * (X + Q * Real.sqrt (X * A) + (Q : ℝ) ^ 2 * Real.sqrt X) := by
    intro a b
    split_ifs with h
    · exact T2.box_term_le hX (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)) h.1 h.2
        (Nat.cast_nonneg Q)
    · linarith
  refine le_trans (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b)
    (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem LCB_typeII {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (H : ℝ → ℝ) (hH : Adm H) (s : ℕ) :
    ∃ (C T₀ : ℝ) (c : ℕ), 0 < C ∧ ∀ T ≥ T₀, ∀ (g₀ : ℕ) (B B' : ℝ) (α β : ℕ → ℝ), 1 ≤ g₀ →
      0 ≤ B → 0 ≤ B' → DB s B α → DB s B' β → SuppLe (A0 θ T) α → SuppLe (A0 θ T) β →
      LCB θ H T g₀ (dconv α β) (C * B * B' * Real.log T ^ c) := by
  have hε := T2.eps_pos hθ'
  obtain ⟨C₁, hC₁, hbox⟩ := P0_box_le H hH
  obtain ⟨C₂, hC₂, hbs⟩ := box_sum_le
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = 2 * s + s * s := ⟨_, rfl⟩
  refine ⟨72 * 3 ^ (2 * k) * C₁ * C₂, Real.exp 1, 2 * k + 2, by positivity, ?_⟩
  intro T hT g₀ B B' α β hg₀ hB hB' hα hβ hsα hsβ r Q hr hQ hgrQ
  have hT2 : 2 ≤ T := by have := Real.add_one_le_exp 1; linarith
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hT
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hg1 : (1 : ℝ) ≤ g₀ := by exact_mod_cast hg₀
  have hgrQ' : (g₀ : ℝ) * r * Q ≤ T ^ θ := by exact_mod_cast hgrQ
  have hQT : (Q : ℝ) ≤ T ^ θ := by
    have h1 : (1 : ℝ) ≤ g₀ * r := by nlinarith
    nlinarith
  have hA1 : 1 ≤ A0 θ T := Real.one_le_rpow hT1 (by unfold eps at *; linarith)
  have hAT : A0 θ T ≤ T := by
    calc A0 θ T ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
      _ = T := Real.rpow_one T
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = Nat.log 2 ⌊T⌋₊ + 1 := ⟨_, rfl⟩
  have hJT : T < (2 : ℝ) ^ J := by
    have h1 : ⌊T⌋₊ < 2 ^ J := by rw [hJ]; exact Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 := Nat.lt_of_floor_lt h1
    exact_mod_cast h2
  have hJz : ∀ {a : ℕ → ℝ}, SuppLe (A0 θ T) a → ∀ n : ℕ, 2 ^ J ≤ n → a n = 0 := by
    intro a ha n hn
    apply ha
    have h : ((2 ^ J : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h
    linarith
  have hJL : (J : ℝ) ≤ 3 * Real.log T := by
    have h1 : 2 ^ Nat.log 2 ⌊T⌋₊ ≤ ⌊T⌋₊ := Nat.pow_log_le_self 2 (Nat.floor_pos.mpr hT1).ne'
    have h2 : ((2 ^ Nat.log 2 ⌊T⌋₊ : ℕ) : ℝ) ≤ T :=
      le_trans (by exact_mod_cast h1) (Nat.floor_le hT0.le)
    push_cast at h2
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    have h4 := Real.log_two_gt_d9
    have h5 : (Nat.log 2 ⌊T⌋₊ : ℝ) ≤ 2 * Real.log T := by nlinarith
    rw [hJ]; push_cast; linarith
  have e1 : α = fun n => ∑ j ∈ Finset.range J, T2.dy α j n := dyadic_decomp α hα.zero (hJz hsα)
  have e2 : β = fun n => ∑ j ∈ Finset.range J, T2.dy β j n := dyadic_decomp β hβ.zero (hJz hsβ)
  have hdec : dconv α β
      = fun m => ∑ p ∈ Finset.range J ×ˢ Finset.range J, dconv (T2.dy α p.1) (T2.dy β p.2) m :=
    (congrArg₂ dconv e1 e2).trans (T2.dconv_sum_sum _ _ _ _)
  rw [hdec]
  have hsub := T2.P0_sum_le hH (Finset.range J ×ˢ Finset.range J)
    (fun p => dconv (T2.dy α p.1) (T2.dy β p.2))
    (fun p _ => ⟨s + s, B * B', (T2.DB_dy hα hB p.1).dconv (T2.DB_dy hβ hB' p.2) hB hB'⟩) hr hT0 Q
  refine le_trans hsub ?_
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (Q : ℝ) * r * T := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by
    rw [hX]
    have h1 : (1 : ℝ) ≤ Q * r := by nlinarith
    nlinarith
  obtain ⟨Lk, hLk⟩ : ∃ Lk : ℝ, Lk = (3 * Real.log T) ^ k := ⟨_, rfl⟩
  have hLk0 : 0 ≤ Lk := by rw [hLk]; positivity
  have hterm : ∀ p : ℕ × ℕ, P0 H (dconv (T2.dy α p.1) (T2.dy β p.2)) r T Q
      ≤ 4 * C₁ * B * B' * Lk ^ 2 *
        (if (2 : ℝ) ^ p.1 ≤ A0 θ T ∧ (2 : ℝ) ^ p.2 ≤ A0 θ T then
          min 1 ((X / ((2 : ℝ) ^ p.1 * 2 ^ p.2)) ^ 2)
          * Real.sqrt (((2 : ℝ) ^ p.1 + (Q : ℝ) ^ 2) * ((2 : ℝ) ^ p.2 + (Q : ℝ) ^ 2))
          * Real.sqrt ((2 : ℝ) ^ p.1 * 2 ^ p.2) else 0) := by
    intro p
    have h1 := hbox T r Q (2 ^ p.1) (2 ^ p.2) (T2.dy α p.1) (T2.dy β p.2) hT0 hr hQ
      Nat.one_le_two_pow Nat.one_le_two_pow (fun m hm => T2.dy_ne_zero hm) (fun m hm => T2.dy_ne_zero hm)
    have ha := T2.sqrt_sum_dy_le hα hB hsα hAT hT p.1
    have hb := T2.sqrt_sum_dy_le hβ hB' hsβ hAT hT p.2
    rw [← hk, ← hLk] at ha hb
    push_cast at h1
    rw [← hX] at h1
    refine le_trans h1 (le_trans (T2.box_combine hC₁.le (le_min zero_le_one (sq_nonneg _))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by positivity) ha hb)
      (le_of_eq ?_))
    split_ifs
    · rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ p.1) (2 ^ p.2)]; ring
    · rw [mul_zero]
  refine le_trans (Finset.sum_le_sum fun p _ => hterm p) ?_
  rw [← Finset.mul_sum, Finset.sum_product]
  have hbs' := hbs J Q X (A0 θ T) hX1 hA1 hQ
  have harith := T2.typeII_arith hθ' hT1 hr hQ hQT
  rw [← hX] at harith
  have hJ2 : (J : ℝ) ^ 2 ≤ (3 * Real.log T) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg J) hJL 2
  have hE0 : 0 ≤ X + Q * Real.sqrt (X * A0 θ T) + (Q : ℝ) ^ 2 * Real.sqrt X := by positivity
  calc 4 * C₁ * B * B' * Lk ^ 2 * _
      ≤ 4 * C₁ * B * B' * Lk ^ 2 *
          (C₂ * (J : ℝ) ^ 2 * (X + Q * Real.sqrt (X * A0 θ T) + (Q : ℝ) ^ 2 * Real.sqrt X)) :=
        mul_le_mul_of_nonneg_left hbs' (by positivity)
    _ ≤ 4 * C₁ * B * B' * Lk ^ 2 * (C₂ * (3 * Real.log T) ^ 2 *
          (2 * (r * T * (Q + (Q : ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ))))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hJ2 hC₂.le) harith hE0 (by positivity)
    _ = _ := by rw [hLk]; ring

theorem LCB_tail {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (H : ℝ → ℝ) (hH : Adm H) (s : ℕ) :
    ∃ C T₀ : ℝ, 0 < C ∧ ∀ T ≥ T₀, ∀ (g₀ : ℕ) (B : ℝ) (b : ℕ → ℝ), 1 ≤ g₀ → 0 ≤ B → DB s B b →
      SuppGt (X0 θ T / g₀) b → LCB θ H T g₀ b (C * B / T) := by
  obtain ⟨C, T₀, hC, hT₀, h⟩ := T2.TW0_tail hθ hθ' H hH s
  refine ⟨2 * C, T₀, by positivity, ?_⟩
  intro T hT g₀ B b hg₀ hB hb hsupp r Q hr hQ hgrQ
  have hT1 : 1 ≤ T := le_trans hT₀ hT
  have hT0 : 0 < T := by linarith
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hg1 : (1 : ℝ) ≤ g₀ := by exact_mod_cast hg₀
  have hgrQ' : (g₀ : ℝ) * r * Q ≤ T ^ θ := by exact_mod_cast hgrQ
  have hTθ : T ^ θ ≤ T := by
    calc T ^ θ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
      _ = T := Real.rpow_one T
  have hbound : ∀ q ∈ Finset.Ioc Q (2 * Q), ∀ ψ : DirichletCharacter ℂ q, ψ.IsPrimitive →
      ‖TW0 H b (2 * π / (q * r * T)) ψ‖ ≤ C * B / T ^ 3 := by
    intro q hq ψ _
    rw [Finset.mem_Ioc] at hq
    refine h T hT g₀ B b hg₀ hB hb hsupp r q ψ hr (by omega) ?_
    have hq2 : (q : ℝ) ≤ 2 * Q := by exact_mod_cast hq.2
    push_cast
    have : (g₀ : ℝ) * r * q ≤ g₀ * r * (2 * Q) :=
      mul_le_mul_of_nonneg_left hq2 (by positivity)
    linarith
  have hP := P0_le_of_forall H b r T Q (by positivity) hbound
  have hQT : (Q : ℝ) ^ 2 ≤ T ^ 2 := by
    have h1 : (Q : ℝ) ≤ g₀ * r * Q := by
      have : (1 : ℝ) ≤ g₀ * r := by nlinarith
      nlinarith
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hrpow : (0 : ℝ) ≤ (Q : ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ) := by positivity
  have hone : 1 ≤ (r : ℝ) * T * (Q + (Q : ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ)) := by
    have h1 : (1 : ℝ) ≤ r * T := by nlinarith
    have h2 : (1 : ℝ) ≤ Q + (Q : ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ) := by linarith
    nlinarith
  have hCB : 0 ≤ 2 * C * B / T := by positivity
  calc P0 H b r T Q ≤ 2 * (Q : ℝ) ^ 2 * (C * B / T ^ 3) := hP
    _ ≤ 2 * T ^ 2 * (C * B / T ^ 3) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        linarith
    _ = 2 * C * B / T := by field_simp
    _ ≤ 2 * C * B / T * (r * T * (Q + (Q : ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ))) :=
        le_mul_of_one_le_right hCB hone

theorem LCB_vaughanII {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (H : ℝ → ℝ) (hH : Adm H) (s : ℕ) :
    ∃ (C T₀ : ℝ) (c : ℕ), 0 < C ∧ ∀ T ≥ T₀, ∀ (g₀ : ℕ) (B B' : ℝ) (M G : ℕ → ℝ), 1 ≤ g₀ →
      0 ≤ B → 0 ≤ B' → DB s B M → DB s B' G → SuppGt (Real.sqrt T / g₀) M →
      SuppGt (Real.sqrt T / g₀) G → LCB θ H T g₀ (dconv M G) (C * B * B' * Real.log T ^ c) := by
  obtain ⟨C₁, T₁, c, hC₁, h1⟩ := LCB_typeII hθ hθ' H hH s
  obtain ⟨C₂, T₂, hC₂, h2⟩ := LCB_tail hθ hθ' H hH (s + s)
  refine ⟨C₁ + 2 * C₂, max (max T₁ T₂) (Real.exp 1), c, by positivity, ?_⟩
  intro T hT g₀ B B' M G hg₀ hB hB' hM hG hsM hsG
  have hTa : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hTb : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hTe : Real.exp 1 ≤ T := le_trans (le_max_right _ _) hT
  have hT1 : 1 ≤ T := by have := Real.add_one_le_exp 1; linarith
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hTe
  have hg0 : (0 : ℝ) < g₀ := by exact_mod_cast hg₀
  have hA0 : 0 ≤ A0 θ T := by unfold A0; positivity
  have hsq0 : 0 ≤ Real.sqrt T / g₀ := by positivity
  have hX : X0 θ T / g₀ ≤ A0 θ T * (Real.sqrt T / g₀) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (T2.X0_le_A0_mul_sqrt hθ' hT1) hg0.le
  have hBB : 0 ≤ B * B' := mul_nonneg hB hB'

  have hDB1 := (hM.cut hB (A0 θ T)).dconv (hG.cut hB' (A0 θ T)) hB hB'
  have hDB2 := (hM.cut hB (A0 θ T)).dconv (hG.cutgt hB' (A0 θ T)) hB hB'
  have hDB3 := (hM.cutgt hB (A0 θ T)).dconv hG hB hB'
  have hS2 : SuppGt (X0 θ T / g₀) (dconv (cut (A0 θ T) M) (cutgt (A0 θ T) G)) :=
    T2.suppGt_mono ((T2.SuppGt_cut hsM _).dconv (SuppGt_cutgt (A0 θ T) G) hsq0 hA0)
      (by rw [mul_comm]; exact hX)
  have hS3 : SuppGt (X0 θ T / g₀) (dconv (cutgt (A0 θ T) M) G) :=
    T2.suppGt_mono ((SuppGt_cutgt (A0 θ T) M).dconv hsG hA0 hsq0) hX
  have hL1 := h1 T hTa g₀ B B' (cut (A0 θ T) M) (cut (A0 θ T) G) hg₀ hB hB'
    (hM.cut hB _) (hG.cut hB' _) (SuppLe_cut _ _) (SuppLe_cut _ _)
  have hL2 := h2 T hTb g₀ (B * B') _ hg₀ hBB hDB2 hS2
  have hL3 := h2 T hTb g₀ (B * B') _ hg₀ hBB hDB3 hS3
  have hdec : dconv M G = fun m => dconv (cut (A0 θ T) M) (cut (A0 θ T) G) m
      + (dconv (cut (A0 θ T) M) (cutgt (A0 θ T) G) m + dconv (cutgt (A0 θ T) M) G m) := by
    funext m
    have e1 := congrFun (dconv_add_left (cut (A0 θ T) M) (cutgt (A0 θ T) M) G) m
    rw [cut_add_cutgt] at e1
    have e2 := congrFun (dconv_add_right (cut (A0 θ T) M) (cut (A0 θ T) G) (cutgt (A0 θ T) G)) m
    rw [cut_add_cutgt] at e2
    rw [e1, e2]
    ring
  rw [hdec]
  refine LCB.mono (T2.LCB_add hH hT0 ⟨_, _, hDB1⟩ ⟨_, _, (hDB2.add hDB3)⟩ hL1
    (T2.LCB_add hH hT0 ⟨_, _, hDB2⟩ ⟨_, _, hDB3⟩ hL2 hL3)) ?_ hT0
  have hLc : 1 ≤ Real.log T ^ c := one_le_pow₀ hL
  have h3 : C₂ * (B * B') / T ≤ C₂ * B * B' * Real.log T ^ c := by
    rw [div_le_iff₀ hT0]
    have h4 : 0 ≤ C₂ * B * B' := by positivity
    nlinarith [mul_nonneg h4 (by linarith : (0 : ℝ) ≤ Real.log T ^ c - 1),
      mul_nonneg (mul_nonneg h4 (by linarith : (0 : ℝ) ≤ Real.log T ^ c)) (by linarith : (0 : ℝ) ≤ T - 1)]
  linarith

end BHB.Arith
end
end Src_BHB_Arith_TypeII

section Src_BHB_Arith_LCListAux1

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real

noncomputable section

namespace BHB.Arith

theorem cut_levels_aux {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) {T : ℝ} (hT : 1 ≤ T) :
    T ^ θ ≤ c0 θ T ∧ c0 θ T ≤ Real.sqrt T ∧ Real.sqrt T ≤ zcut θ T ∧ zcut θ T ≤ A0 θ T ∧
    c0 θ T * zcut θ T = A0 θ T ∧ c0 θ T * A0 θ T = X0 θ T ∧ X0 θ T ≤ zcut θ T * A0 θ T ∧
    X0 θ T ≤ A0 θ T * Real.sqrt T ∧ T ^ θ * Wsc θ T ^ 2 = X1 θ T ∧ 1 ≤ Wsc θ T ∧ 1 ≤ c0 θ T := by
  have hT0 : 0 < T := by linarith
  have he : eps θ = (1 - 2 * θ) / 40 := rfl
  have hmono : ∀ a b : ℝ, a ≤ b → T ^ a ≤ T ^ b :=
    fun a b h => Real.rpow_le_rpow_of_exponent_le hT h
  have hsqrt : Real.sqrt T = T ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow T
  unfold c0 zcut A0 X0 Wsc X1
  rw [hsqrt]
  refine ⟨hmono _ _ ?_, hmono _ _ ?_, hmono _ _ ?_, hmono _ _ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [he]; linarith
  · rw [he]; linarith
  · rw [he]; linarith
  · rw [he]; linarith
  · rw [← Real.rpow_add hT0]; congr 1; ring
  · rw [← Real.rpow_add hT0]; congr 1; ring
  · rw [← Real.rpow_add hT0]; exact hmono _ _ (by rw [he]; linarith)
  · rw [← Real.rpow_add hT0]; exact hmono _ _ (by rw [he]; linarith)
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le, ← Real.rpow_add hT0]
    congr 1; push_cast; ring
  · exact Real.one_le_rpow hT (by rw [he]; linarith)
  · exact Real.one_le_rpow hT (by rw [he]; linarith)

theorem wp8_c0_pos (θ : ℝ) {T : ℝ} (hT : 0 < T) : 0 < c0 θ T := Real.rpow_pos_of_pos hT _

theorem wp8_A0_pos (θ : ℝ) {T : ℝ} (hT : 0 < T) : 0 < A0 θ T := Real.rpow_pos_of_pos hT _

theorem wp8_zcut_pos (θ : ℝ) {T : ℝ} (hT : 0 < T) : 0 < zcut θ T := Real.rpow_pos_of_pos hT _

theorem wp8_X0_pos (θ : ℝ) {T : ℝ} (hT : 0 < T) : 0 < X0 θ T := Real.rpow_pos_of_pos hT _

theorem wp8_large_T {T : ℝ} (hT : Real.exp 1 ≤ T) : 1 ≤ T ∧ 0 < T ∧ 1 ≤ Real.log T := by
  have h1 : (1 : ℝ) ≤ T := le_trans (Real.one_le_exp zero_le_one) hT
  have h0 : (0 : ℝ) < T := by linarith
  exact ⟨h1, h0, (Real.le_log_iff_exp_le h0).mpr hT⟩

theorem wp8_delta_zero : delta 0 = 0 := by simp [delta]

theorem wp8_convL_zero (l : List (ℕ → ℝ)) : convL l 0 = 0 := by
  cases l with
  | nil => exact wp8_delta_zero
  | cons f l => exact dconv_zero_right _ _

theorem wp8_delta_dconv {a : ℕ → ℝ} (ha : a 0 = 0) : dconv delta a = a := by
  rw [dconv_comm, dconv_delta ha]

theorem wp8_DB_delta (s : ℕ) : DB s 1 delta := by
  intro n
  by_cases h : n = 1
  · subst h
    simp [delta, dtau_one_right]
  · have h1 : delta n = 0 := by simp [delta, h]
    rw [h1, abs_zero]
    have h2 : 0 ≤ 1 + Real.log n := by
      have := Real.log_natCast_nonneg n
      linarith
    exact mul_nonneg (mul_nonneg zero_le_one (pow_nonneg h2 s)) (dtau_nonneg s n)

theorem wp8_SuppLe_delta {X : ℝ} (hX : 1 ≤ X) : SuppLe X delta := by
  intro n hn
  have : n ≠ 1 := by
    rintro rfl
    norm_num at hn
    linarith
  simp [delta, this]

theorem SuppLe.mono_wp8 {X Y : ℝ} {a : ℕ → ℝ} (h : SuppLe X a) (hXY : X ≤ Y) : SuppLe Y a :=
  fun n hn => h n (lt_of_le_of_lt hXY hn)

theorem SuppGt.mono_wp8 {X Y : ℝ} {a : ℕ → ℝ} (h : SuppGt X a) (hXY : Y ≤ X) : SuppGt Y a :=
  fun n hn => h n (le_trans hn hXY)

theorem wp8_dconv_split_left (X : ℝ) (a b : ℕ → ℝ) (m : ℕ) :
    dconv a b m = dconv (cut X a) b m + dconv (cutgt X a) b m := by
  have h := dconv_add_left (cut X a) (cutgt X a) b
  rw [cut_add_cutgt] at h
  exact congrFun h m

theorem wp8_dconv_split_right (X : ℝ) (a b : ℕ → ℝ) (m : ℕ) :
    dconv a b m = dconv a (cut X b) m + dconv a (cutgt X b) m := by
  have h := dconv_add_right a (cut X b) (cutgt X b)
  rw [cut_add_cutgt] at h
  exact congrFun h m

theorem wp8_dconv_right_comm (a b c : ℕ → ℝ) : dconv (dconv a b) c = dconv (dconv a c) b := by
  rw [dconv_assoc, dconv_comm b c, ← dconv_assoc]

theorem IsRough.mono_wp8 {θ T B B' : ℝ} {f : ℕ → ℝ} (h : IsRough θ T B f) (hB : B ≤ B')
    (hB0 : 0 ≤ B) : IsRough θ T B' f :=
  ⟨h.1.mono le_rfl hB hB0, h.2⟩

theorem wp8_one_add_log_nat_nonneg (g : ℕ) : 0 ≤ 1 + Real.log g := by
  have := Real.log_natCast_nonneg g
  linarith

theorem IsSmooth.DB_wp8 {B : ℝ} {f : ℕ → ℝ} (h : IsSmooth B f) : DB 2 B f := by
  obtain ⟨i, g, D, hi, hg, hD, rfl, hB⟩ := h
  have h1 : 1 ≤ dtau 2 D := one_le_dtau (by norm_num) (by omega)
  have h2 : 0 ≤ (1 + Real.log g) ^ 2 := sq_nonneg _
  refine (DB_sml hi hg D).mono le_rfl (le_trans ?_ hB) h2
  exact le_mul_of_one_le_right h2 h1

theorem wp8_atom_DB {θ T B : ℝ} {f : ℕ → ℝ} (h : IsRough θ T B f ∨ IsSmooth B f) : DB 2 B f := by
  rcases h with h | h
  · exact h.1
  · exact h.DB_wp8

theorem LCB.add_wp8 {θ : ℝ} {H : ℝ → ℝ} (hH : Adm H) {T : ℝ} (hT : 0 < T) {g₀ : ℕ} {b b' : ℕ → ℝ}
    {K K' : ℝ} (hb : ∃ (s : ℕ) (B : ℝ), DB s B b) (hb' : ∃ (s : ℕ) (B : ℝ), DB s B b')
    (h : LCB θ H T g₀ b K) (h' : LCB θ H T g₀ b' K') :
    LCB θ H T g₀ (fun m => b m + b' m) (K + K') := by
  have key := LCB.sum (θ := θ) hH hT (g₀ := g₀) (Finset.univ : Finset Bool)
    (fun i => if i then b else b') (fun i => if i then K else K')
    (by intro i _; cases i <;> simpa) (by intro i _; cases i <;> simpa)
  simpa using key

theorem LCB_cross_aux {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (H : ℝ → ℝ) (hH : Adm H) (s : ℕ) :
    ∃ (C T₀ : ℝ) (c : ℕ), 0 < C ∧ ∀ T ≥ T₀, ∀ (g₀ : ℕ) (BF Bf BR K : ℝ) (F f R : ℕ → ℝ),
      1 ≤ g₀ → 0 ≤ BF → 0 ≤ Bf → 0 ≤ BR → DB s BF F → SuppLe (c0 θ T) F → IsRough θ T Bf f →
      DB s BR R → LCB θ H T g₀ (dconv (cut (c0 θ T) (dconv F f)) R) K →
      LCB θ H T g₀ (dconv (dconv F f) R) (K + C * BF * Bf * BR * Real.log T ^ c) := by
  obtain ⟨C1, T1, c1, hC1, h1⟩ := LCB_typeII hθ hθ' H hH (s + 2)
  obtain ⟨C2, T2, hC2, h2⟩ := LCB_tail hθ hθ' H hH (s + 2 + s)
  refine ⟨C1 + C2, max (max T1 T2) (Real.exp 1), c1, by positivity, ?_⟩
  intro T hT g₀ BF Bf BR K F f R hg₀ hBF hBf hBR hF hFs hf hR hK
  have hT1 : T1 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T2 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  obtain ⟨hTone, hT0, hL⟩ := wp8_large_T (le_trans (le_max_right _ _) hT)
  obtain ⟨-, -, -, -, hl5, hl6, -, -, -, -, -⟩ := cut_levels_aux hθ hθ' hTone
  have hc0 := wp8_c0_pos θ hT0
  have hA0 := wp8_A0_pos θ hT0
  have hz := wp8_zcut_pos θ hT0
  have hX0 := wp8_X0_pos θ hT0
  have hBB : 0 ≤ BF * Bf := mul_nonneg hBF hBf
  have hFf : DB (s + 2) (BF * Bf) (dconv F f) := hF.dconv hf.1 hBF hBf
  have hαDB : DB (s + 2) (BF * Bf) (cutgt (c0 θ T) (dconv F f)) := hFf.cutgt hBB _
  have hαle : SuppLe (A0 θ T) (cutgt (c0 θ T) (dconv F f)) := by
    intro n hn
    have h0 : dconv F f n = 0 := by
      have := SuppLe.dconv hFs hf.2 hc0.le hz.le
      rw [hl5] at this
      exact this n hn
    unfold cutgt
    rw [h0, ite_self]
  have hαgt : SuppGt (c0 θ T) (cutgt (c0 θ T) (dconv F f)) := SuppGt_cutgt _ _
  have hR' : DB (s + 2) BR R := hR.mono (by omega) le_rfl hBR
  have hII := h1 T hT1 g₀ (BF * Bf) BR (cutgt (c0 θ T) (dconv F f)) (cut (A0 θ T) R) hg₀ hBB hBR
    hαDB (hR'.cut hBR _) hαle (SuppLe_cut _ _)
  have htailDB : DB (s + 2 + s) (BF * Bf * BR)
      (dconv (cutgt (c0 θ T) (dconv F f)) (cutgt (A0 θ T) R)) :=
    hαDB.dconv (hR.cutgt hBR _) hBB hBR
  have htailS : SuppGt (X0 θ T / g₀)
      (dconv (cutgt (c0 θ T) (dconv F f)) (cutgt (A0 θ T) R)) := by
    have := SuppGt.dconv hαgt (SuppGt_cutgt (A0 θ T) R) hc0.le hA0.le
    rw [hl6] at this
    exact this.mono_wp8 (div_le_self hX0.le (by exact_mod_cast hg₀))
  have htail := h2 T hT2 g₀ (BF * Bf * BR) _ hg₀ (mul_nonneg hBB hBR) htailDB htailS
  have hdec : dconv (dconv F f) R = fun m => dconv (cut (c0 θ T) (dconv F f)) R m
      + (dconv (cutgt (c0 θ T) (dconv F f)) (cut (A0 θ T) R) m
        + dconv (cutgt (c0 θ T) (dconv F f)) (cutgt (A0 θ T) R) m) := by
    funext m
    rw [wp8_dconv_split_left (c0 θ T) (dconv F f) R m,
      wp8_dconv_split_right (A0 θ T) (cutgt (c0 θ T) (dconv F f)) R m]
  rw [hdec]
  have hsum := LCB.add_wp8 hH hT0
    ⟨_, _, ((hFf.cut hBB (c0 θ T)).dconv hR hBB hBR)⟩
    ⟨_, _, ((hαDB.dconv (hR'.cut hBR (A0 θ T)) hBB hBR).add
      (htailDB.mono (by omega) le_rfl (mul_nonneg hBB hBR)))⟩
    hK (LCB.add_wp8 hH hT0 ⟨_, _, hαDB.dconv (hR'.cut hBR (A0 θ T)) hBB hBR⟩ ⟨_, _, htailDB⟩ hII htail)
  refine hsum.mono ?_ hT0
  have hP : 0 ≤ BF * Bf * BR := mul_nonneg hBB hBR
  have hLc : 1 ≤ Real.log T ^ c1 := one_le_pow₀ hL
  have h3 : C2 * (BF * Bf * BR) / T ≤ C2 * (BF * Bf * BR) * Real.log T ^ c1 :=
    calc C2 * (BF * Bf * BR) / T ≤ C2 * (BF * Bf * BR) :=
          div_le_self (mul_nonneg hC2.le hP) hTone
      _ ≤ C2 * (BF * Bf * BR) * Real.log T ^ c1 :=
          le_mul_of_one_le_right (mul_nonneg hC2.le hP) hLc
  linarith [h3]

theorem isRough_cut_sml_aux (θ T : ℝ) {i g : ℕ} (hi : i ≤ 2) (hg : 1 ≤ g) (D : ℕ) :
    IsRough θ T ((1 + Real.log g) ^ 2) (cut (zcut θ T) (sml i g D)) :=
  ⟨(DB_sml hi hg D).cut (sq_nonneg _) _, SuppLe_cut _ _⟩

theorem wp8_cutgt_cutgt_of_le {X Y : ℝ} (h : X ≤ Y) (a : ℕ → ℝ) (n : ℕ) :
    cutgt Y a n = cutgt Y (cutgt X a) n := by
  unfold cutgt
  by_cases hn : Y < (n : ℝ)
  · rw [if_pos hn, if_pos hn, if_pos (lt_of_le_of_lt h hn)]
  · rw [if_neg hn, if_neg hn]

theorem LCB_smooth_split_aux {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (H : ℝ → ℝ) (hH : Adm H)
    (s : ℕ) :
    ∃ (C T₀ : ℝ) (c : ℕ), 0 < C ∧ ∀ T ≥ T₀, ∀ (g₀ : ℕ) (BF BR K : ℝ) (F R : ℕ → ℝ) (i g D : ℕ),
      1 ≤ g₀ → 0 ≤ BF → 0 ≤ BR → DB s BF F → SuppLe (c0 θ T) F → DB s BR R → i ≤ 2 → 1 ≤ g →
      1 ≤ D → LCB θ H T g₀ (dconv (dconv F (cut (zcut θ T) (sml i g D))) R) K →
      LCB θ H T g₀ (dconv (dconv F (sml i g D)) R)
        (K + C * BF * ((1 + Real.log g) ^ 2 * dtau 2 D) * BR * Real.log T ^ c) := by
  obtain ⟨C1, T1, hC1, h1⟩ := LCB_typeI hθ hθ' H hH (s + s)
  obtain ⟨C2, T2, c2, hC2, h2⟩ := LCB_typeII hθ hθ' H hH (s + s + 2)
  obtain ⟨C3, T3, hC3, h3⟩ := LCB_tail hθ hθ' H hH (2 + (s + s))
  refine ⟨C1 + C2 + C3, max (max (max T1 T2) T3) (Real.exp 1), c2, by positivity, ?_⟩
  intro T hT g₀ BF BR K F R i g D hg₀ hBF hBR hF hFs hR hi hg hD hK
  have hT1 : T1 ≤ T :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hT
  have hT2 : T2 ≤ T :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hT
  have hT3 : T3 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  obtain ⟨hTone, hT0, hL⟩ := wp8_large_T (le_trans (le_max_right _ _) hT)
  obtain ⟨-, -, -, hl4, -, -, hl7, -, -, -, -⟩ := cut_levels_aux hθ hθ' hTone
  have hA0 := wp8_A0_pos θ hT0
  have hz := wp8_zcut_pos θ hT0
  have hX0 := wp8_X0_pos θ hT0
  have hG : 0 ≤ (1 + Real.log g) ^ 2 := sq_nonneg _
  have hτD : 1 ≤ dtau 2 D := one_le_dtau (by norm_num) (by omega)
  have hBB : 0 ≤ BF * BR := mul_nonneg hBF hBR
  have hf : DB 2 ((1 + Real.log g) ^ 2) (sml i g D) := DB_sml hi hg D
  have hFR : DB (s + s) (BF * BR) (dconv F R) := hF.dconv hR hBF hBR

  have hmidDB : DB 2 ((1 + Real.log g) ^ 2)
      (cut (A0 θ T) (cutgt (zcut θ T) (sml i g D))) := (hf.cutgt hG _).cut hG _
  have hmidGt : SuppGt (zcut θ T) (cut (A0 θ T) (cutgt (zcut θ T) (sml i g D))) := by
    intro n hn
    unfold cut
    rw [SuppGt_cutgt (zcut θ T) (sml i g D) n hn, ite_self]

  have hI := h1 T hT1 g₀ (BF * BR) (dconv F R) i g D hg₀ hBB hFR hi hg hD

  have hII := h2 T hT2 g₀ ((1 + Real.log g) ^ 2) (BF * BR)
    (cut (A0 θ T) (cutgt (zcut θ T) (sml i g D))) (cut (A0 θ T) (dconv F R)) hg₀ hG hBB
    (hmidDB.mono (by omega) le_rfl hG) ((hFR.cut hBB _).mono (by omega) le_rfl hBB)
    (SuppLe_cut _ _) (SuppLe_cut _ _)

  have htailDB : DB (2 + (s + s)) ((1 + Real.log g) ^ 2 * (BF * BR))
      (dconv (cut (A0 θ T) (cutgt (zcut θ T) (sml i g D))) (cutgt (A0 θ T) (dconv F R))) :=
    hmidDB.dconv (hFR.cutgt hBB _) hG hBB
  have htailS : SuppGt (X0 θ T / g₀)
      (dconv (cut (A0 θ T) (cutgt (zcut θ T) (sml i g D))) (cutgt (A0 θ T) (dconv F R))) := by
    have := SuppGt.dconv hmidGt (SuppGt_cutgt (A0 θ T) (dconv F R)) hz.le hA0.le
    exact this.mono_wp8 (le_trans (div_le_self hX0.le (by exact_mod_cast hg₀)) hl7)
  have htail := h3 T hT3 g₀ _ _ hg₀ (mul_nonneg hG hBB) htailDB htailS

  have hdec : dconv (dconv F (sml i g D)) R = fun m =>
      dconv (dconv F (cut (zcut θ T) (sml i g D))) R m
      + ((dconv (cut (A0 θ T) (cutgt (zcut θ T) (sml i g D))) (cut (A0 θ T) (dconv F R)) m
          + dconv (cut (A0 θ T) (cutgt (zcut θ T) (sml i g D))) (cutgt (A0 θ T) (dconv F R)) m)
        + dconv (dconv F R) (cutgt (A0 θ T) (sml i g D)) m) := by
    funext m
    rw [wp8_dconv_right_comm F (sml i g D) R, wp8_dconv_split_right (zcut θ T) (dconv F R) (sml i g D) m,
      wp8_dconv_split_right (A0 θ T) (dconv F R) (cutgt (zcut θ T) (sml i g D)) m,
      wp8_dconv_right_comm F (cut (zcut θ T) (sml i g D)) R,
      dconv_comm (dconv F R) (cut (A0 θ T) (cutgt (zcut θ T) (sml i g D))),
      wp8_dconv_split_right (A0 θ T) (cut (A0 θ T) (cutgt (zcut θ T) (sml i g D))) (dconv F R) m]
    have e : cutgt (A0 θ T) (cutgt (zcut θ T) (sml i g D)) = cutgt (A0 θ T) (sml i g D) := by
      funext n
      exact (wp8_cutgt_cutgt_of_le hl4 _ n).symm
    rw [e]
  rw [hdec]
  have hDBII : DB (2 + (s + s)) ((1 + Real.log g) ^ 2 * (BF * BR))
      (dconv (cut (A0 θ T) (cutgt (zcut θ T) (sml i g D))) (cut (A0 θ T) (dconv F R))) :=
    hmidDB.dconv (hFR.cut hBB _) hG hBB
  have hDBI : DB (s + s + 2) (BF * BR * (1 + Real.log g) ^ 2)
      (dconv (dconv F R) (cutgt (A0 θ T) (sml i g D))) :=
    hFR.dconv (hf.cutgt hG _) hBB hG
  have hsum := LCB.add_wp8 hH hT0
    ⟨_, _, (((hF.dconv (hf.cut hG (zcut θ T)) hBF hG).dconv hR (mul_nonneg hBF hG) hBR))⟩
    ⟨_, _, ((hDBII.add htailDB).mono (show 2 + (s + s) ≤ s + s + 2 by omega) le_rfl
        (by positivity)).add hDBI⟩
    hK (LCB.add_wp8 hH hT0 ⟨_, _, hDBII.add htailDB⟩ ⟨_, _, hDBI⟩
      (LCB.add_wp8 hH hT0 ⟨_, _, hDBII⟩ ⟨_, _, htailDB⟩ hII htail) hI)
  refine hsum.mono ?_ hT0
  have hLc : 1 ≤ Real.log T ^ c2 := one_le_pow₀ hL
  have hP : 0 ≤ (1 + Real.log g) ^ 2 * (BF * BR) := mul_nonneg hG hBB
  have hPD : (1 + Real.log g) ^ 2 * (BF * BR) ≤ BF * ((1 + Real.log g) ^ 2 * dtau 2 D) * BR := by
    have : (1 + Real.log g) ^ 2 * (BF * BR) * 1 ≤ (1 + Real.log g) ^ 2 * (BF * BR) * dtau 2 D :=
      mul_le_mul_of_nonneg_left hτD hP
    nlinarith [this]
  have hPD0 : 0 ≤ BF * ((1 + Real.log g) ^ 2 * dtau 2 D) * BR := le_trans hP hPD
  have e1 : C2 * (1 + Real.log g) ^ 2 * (BF * BR) * Real.log T ^ c2
      ≤ C2 * (BF * ((1 + Real.log g) ^ 2 * dtau 2 D) * BR) * Real.log T ^ c2 := by
    have := mul_le_mul_of_nonneg_left hPD hC2.le
    have := mul_le_mul_of_nonneg_right this (le_trans zero_le_one hLc)
    linarith [this]
  have e2 : C3 * ((1 + Real.log g) ^ 2 * (BF * BR)) / T
      ≤ C3 * (BF * ((1 + Real.log g) ^ 2 * dtau 2 D) * BR) * Real.log T ^ c2 :=
    calc C3 * ((1 + Real.log g) ^ 2 * (BF * BR)) / T
        ≤ C3 * ((1 + Real.log g) ^ 2 * (BF * BR)) := div_le_self (mul_nonneg hC3.le hP) hTone
      _ ≤ C3 * (BF * ((1 + Real.log g) ^ 2 * dtau 2 D) * BR) :=
          mul_le_mul_of_nonneg_left hPD hC3.le
      _ ≤ C3 * (BF * ((1 + Real.log g) ^ 2 * dtau 2 D) * BR) * Real.log T ^ c2 :=
          le_mul_of_one_le_right (mul_nonneg hC3.le hPD0) hLc
  have e3 : C1 * (BF * BR) * ((1 + Real.log g) ^ 2 * dtau 2 D)
      ≤ C1 * (BF * ((1 + Real.log g) ^ 2 * dtau 2 D) * BR) * Real.log T ^ c2 := by
    have := le_mul_of_one_le_right (mul_nonneg hC1.le hPD0) hLc
    linarith [this]
  linarith [e1, e2, e3]

theorem LCB_prefix_aux {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (H : ℝ → ℝ) (hH : Adm H) (N : ℕ) :
    ∀ n ≤ N, ∃ (C T₀ : ℝ) (c : ℕ), 0 < C ∧ ∀ T ≥ T₀, ∀ (g₀ : ℕ) (BF B : ℝ) (F : ℕ → ℝ)
      (l : List (ℕ → ℝ)), 1 ≤ g₀ → 0 ≤ BF → 1 ≤ B → DB (2 * (N - n)) BF F → SuppLe (c0 θ T) F →
      l.length = n → (∀ f ∈ l, IsRough θ T B f ∨ IsSmooth B f) →
      LCB θ H T g₀ (dconv F (convL l)) (C * BF * B ^ n * Real.log T ^ c) := by
  intro n
  induction n with
  | zero =>
    intro _
    obtain ⟨C1, T1, c1, hC1, h1⟩ := LCB_typeII hθ hθ' H hH (2 * N)
    refine ⟨C1, max T1 1, c1, hC1, ?_⟩
    intro T hT g₀ BF B F l hg₀ hBF hB hF hFs hl hat
    have hT1 : T1 ≤ T := le_trans (le_max_left _ _) hT
    have hTone : 1 ≤ T := le_trans (le_max_right _ _) hT
    obtain ⟨-, hl2, hl3, hl4, -, -, -, -, -, -, hl11⟩ := cut_levels_aux hθ hθ' hTone
    have hcA : c0 θ T ≤ A0 θ T := le_trans hl2 (le_trans hl3 hl4)
    have hl' : l = [] := List.length_eq_zero_iff.mp hl
    subst hl'
    have key := h1 T hT1 g₀ BF 1 F delta hg₀ hBF zero_le_one (by simpa using hF) (wp8_DB_delta _)
      (hFs.mono_wp8 hcA) (wp8_SuppLe_delta (le_trans hl11 hcA))
    simpa [convL] using key
  | succ n ih =>
    intro hn
    obtain ⟨Cn, Tn, cn, hCn, hn'⟩ := ih (by omega)
    obtain ⟨Cx, Tx, cx, hCx, hx⟩ := LCB_cross_aux hθ hθ' H hH (2 * N)
    obtain ⟨Cs, Ts, cs, hCs, hs⟩ := LCB_smooth_split_aux hθ hθ' H hH (2 * N)
    refine ⟨Cn + Cx + Cs, max (max (max Tn Tx) Ts) (Real.exp 1), max (max cn cx) cs,
      by positivity, ?_⟩
    intro T hT g₀ BF B F l hg₀ hBF hB hF hFs hl hat
    have hTn : Tn ≤ T :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hT
    have hTx : Tx ≤ T :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hT
    have hTs : Ts ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
    obtain ⟨hTone, hT0, hL⟩ := wp8_large_T (le_trans (le_max_right _ _) hT)
    have hB0 : 0 ≤ B := le_trans zero_le_one hB
    obtain ⟨f, l', rfl⟩ : ∃ f l', l = f :: l' := by
      cases l with
      | nil => simp at hl
      | cons f l' => exact ⟨f, l', rfl⟩
    have hl' : l'.length = n := by simpa using hl
    have hat' : ∀ f ∈ l', IsRough θ T B f ∨ IsSmooth B f :=
      fun f hf => hat f (List.mem_cons_of_mem _ hf)
    have hR : DB (2 * N) (B ^ n) (convL l') := by
      have := DB_convL hB l' (fun f hf => wp8_atom_DB (hat' f hf))
      rw [hl'] at this
      exact this.mono (by omega) le_rfl (pow_nonneg hB0 n)
    have hF' : DB (2 * N) BF F := hF.mono (by omega) le_rfl hBF
    have hBn : 0 ≤ B ^ n := pow_nonneg hB0 n
    have hP : 0 ≤ BF * B ^ (n + 1) := mul_nonneg hBF (pow_nonneg hB0 _)
    have hcn : Real.log T ^ cn ≤ Real.log T ^ max (max cn cx) cs :=
      pow_le_pow_right₀ hL (le_trans (le_max_left _ _) (le_max_left _ _))
    have hcx : Real.log T ^ cx ≤ Real.log T ^ max (max cn cx) cs :=
      pow_le_pow_right₀ hL (le_trans (le_max_right _ _) (le_max_left _ _))
    have hcs : Real.log T ^ cs ≤ Real.log T ^ max (max cn cx) cs :=
      pow_le_pow_right₀ hL (le_max_right _ _)

    have rough : ∀ f₀ : ℕ → ℝ, IsRough θ T B f₀ →
        LCB θ H T g₀ (dconv (dconv F f₀) (convL l'))
          ((Cn + Cx) * (BF * B ^ (n + 1)) * Real.log T ^ max (max cn cx) cs) := by
      intro f₀ hf₀
      have hpre : DB (2 * (N - n)) (BF * B) (cut (c0 θ T) (dconv F f₀)) :=
        ((hF.dconv hf₀.1 hBF hB0).cut (mul_nonneg hBF hB0) (c0 θ T)).mono (by omega) le_rfl
          (mul_nonneg hBF hB0)
      have hK := hn' T hTn g₀ (BF * B) B _ l' hg₀ (mul_nonneg hBF hB0) hB hpre (SuppLe_cut _ _)
        hl' hat'
      have key := hx T hTx g₀ BF B (B ^ n) _ F f₀ (convL l') hg₀ hBF hB0 hBn hF' hFs hf₀ hR hK
      refine key.mono ?_ hT0
      have e1 : Cn * (BF * B) * B ^ n * Real.log T ^ cn
          ≤ Cn * (BF * B ^ (n + 1)) * Real.log T ^ max (max cn cx) cs := by
        have : Cn * (BF * B) * B ^ n = Cn * (BF * B ^ (n + 1)) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hcn (mul_nonneg hCn.le hP)
      have e2 : Cx * BF * B * B ^ n * Real.log T ^ cx
          ≤ Cx * (BF * B ^ (n + 1)) * Real.log T ^ max (max cn cx) cs := by
        have : Cx * BF * B * B ^ n = Cx * (BF * B ^ (n + 1)) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hcx (mul_nonneg hCx.le hP)
      linarith [e1, e2]
    show LCB θ H T g₀ (dconv F (dconv f (convL l'))) _
    rw [← dconv_assoc]
    have hLm : 0 ≤ Real.log T ^ max (max cn cx) cs := pow_nonneg (le_trans zero_le_one hL) _
    rcases hat f List.mem_cons_self with hf | ⟨i, g, D, hi, hg, hD, rfl, hBD⟩
    · refine (rough f hf).mono ?_ hT0
      have : 0 ≤ Cs * (BF * B ^ (n + 1)) * Real.log T ^ max (max cn cx) cs :=
        mul_nonneg (mul_nonneg hCs.le hP) hLm
      linarith [this]
    · have hG0 : 0 ≤ (1 + Real.log g) ^ 2 := sq_nonneg _
      have hτD : 1 ≤ dtau 2 D := one_le_dtau (by norm_num) (by omega)
      have hG : (1 + Real.log g) ^ 2 ≤ B := le_trans (le_mul_of_one_le_right hG0 hτD) hBD
      have hrz : IsRough θ T B (cut (zcut θ T) (sml i g D)) :=
        (isRough_cut_sml_aux θ T hi hg D).mono_wp8 hG hG0
      have key := hs T hTs g₀ BF (B ^ n) _ F (convL l') i g D hg₀ hBF hBn hF' hFs hR hi hg hD
        (rough _ hrz)
      refine key.mono ?_ hT0
      have hGD0 : 0 ≤ (1 + Real.log g) ^ 2 * dtau 2 D := mul_nonneg hG0 (le_trans zero_le_one hτD)
      have e3 : Cs * BF * ((1 + Real.log g) ^ 2 * dtau 2 D) * B ^ n * Real.log T ^ cs
          ≤ Cs * (BF * B ^ (n + 1)) * Real.log T ^ max (max cn cx) cs := by
        have h1 : Cs * BF * ((1 + Real.log g) ^ 2 * dtau 2 D) * B ^ n
            ≤ Cs * (BF * B ^ (n + 1)) := by
          have : Cs * (BF * B ^ (n + 1)) = Cs * BF * B * B ^ n := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hBD (mul_nonneg hCs.le hBF)) hBn
        calc Cs * BF * ((1 + Real.log g) ^ 2 * dtau 2 D) * B ^ n * Real.log T ^ cs
            ≤ Cs * (BF * B ^ (n + 1)) * Real.log T ^ cs :=
              mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_trans zero_le_one hL) _)
          _ ≤ Cs * (BF * B ^ (n + 1)) * Real.log T ^ max (max cn cx) cs :=
              mul_le_mul_of_nonneg_left hcs (mul_nonneg hCs.le hP)
      linarith [e3]

theorem LCB_convL_reduced_aux {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (H : ℝ → ℝ) (hH : Adm H)
    (N : ℕ) :
    ∃ (C T₀ : ℝ) (c : ℕ), 0 < C ∧ ∀ T ≥ T₀, ∀ (g₀ : ℕ) (B : ℝ) (l : List (ℕ → ℝ)), 1 ≤ g₀ →
      1 ≤ B → l.length ≤ N → (∀ f ∈ l, IsRough θ T B f ∨ IsSmooth B f) →
      LCB θ H T g₀ (convL l) (C * B ^ N * Real.log T ^ c) := by
  have h := LCB_prefix_aux hθ hθ' H hH N
  have h' : ∀ n : ℕ, ∃ (C T₀ : ℝ) (c : ℕ), 0 < C ∧ (n ≤ N → ∀ T ≥ T₀, ∀ (g₀ : ℕ) (BF B : ℝ)
      (F : ℕ → ℝ) (l : List (ℕ → ℝ)), 1 ≤ g₀ → 0 ≤ BF → 1 ≤ B → DB (2 * (N - n)) BF F →
      SuppLe (c0 θ T) F → l.length = n → (∀ f ∈ l, IsRough θ T B f ∨ IsSmooth B f) →
      LCB θ H T g₀ (dconv F (convL l)) (C * BF * B ^ n * Real.log T ^ c)) := by
    intro n
    by_cases hn : n ≤ N
    · obtain ⟨C, T₀, c, hC, hh⟩ := h n hn
      exact ⟨C, T₀, c, hC, fun _ => hh⟩
    · exact ⟨1, 0, 0, one_pos, fun hh => absurd hh hn⟩
  choose Cf Tf cf hCf hf using h'
  refine ⟨∑ n ∈ Finset.range (N + 1), Cf n,
    max (∑ n ∈ Finset.range (N + 1), |Tf n|) (Real.exp 1),
    ∑ n ∈ Finset.range (N + 1), cf n, ?_, ?_⟩
  · exact Finset.sum_pos (fun n _ => hCf n) ⟨0, by simp⟩
  intro T hT g₀ B l hg₀ hB hl hat
  obtain ⟨hTone, hT0, hL⟩ := wp8_large_T (le_trans (le_max_right _ _) hT)
  have hmem : l.length ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  have hTf : Tf l.length ≤ T := by
    refine le_trans (le_trans (le_abs_self _) ?_) (le_trans (le_max_left _ _) hT)
    exact Finset.single_le_sum (f := fun n => |Tf n|) (fun n _ => abs_nonneg _) hmem
  have hCle : Cf l.length ≤ ∑ n ∈ Finset.range (N + 1), Cf n :=
    Finset.single_le_sum (f := Cf) (fun n _ => (hCf n).le) hmem
  have hcle : cf l.length ≤ ∑ n ∈ Finset.range (N + 1), cf n :=
    Finset.single_le_sum (f := cf) (fun n _ => Nat.zero_le _) hmem
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hl11⟩ := cut_levels_aux hθ hθ' hTone
  have key := hf l.length hl T hTf g₀ 1 B delta l hg₀ zero_le_one hB (wp8_DB_delta _)
    (wp8_SuppLe_delta hl11) rfl hat
  rw [wp8_delta_dconv (wp8_convL_zero l)] at key
  refine key.mono ?_ hT0
  have hB0 : 0 ≤ B := le_trans zero_le_one hB
  have hL0 : 0 ≤ Real.log T := le_trans zero_le_one hL
  calc Cf l.length * 1 * B ^ l.length * Real.log T ^ cf l.length
      = Cf l.length * B ^ l.length * Real.log T ^ cf l.length := by ring
    _ ≤ (∑ n ∈ Finset.range (N + 1), Cf n) * B ^ N
          * Real.log T ^ (∑ n ∈ Finset.range (N + 1), cf n) :=
        mul_le_mul (mul_le_mul hCle (pow_le_pow_right₀ hB hl) (pow_nonneg hB0 _)
            (le_trans (hCf _).le hCle))
          (pow_le_pow_right₀ hL hcle) (pow_nonneg hL0 _)
          (mul_nonneg (le_trans (hCf _).le hCle) (pow_nonneg hB0 _))

theorem wp8_P0_sum_le {H : ℝ → ℝ} (hH : Adm H) {T : ℝ} (hT : 0 < T) {r : ℕ} (hr : 1 ≤ r) (Q : ℕ)
    {ι : Type*} (S : Finset ι) (b : ι → ℕ → ℝ) (hb : ∀ i ∈ S, ∃ (s : ℕ) (B : ℝ), DB s B (b i)) :
    P0 H (fun m => ∑ i ∈ S, b i m) r T Q ≤ ∑ i ∈ S, P0 H (b i) r T Q := by
  unfold P0
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun q hq => ?_
  have hq0 : 0 < q := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hq).1
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ψ _ => ?_) (by positivity)
  have hc : 0 < 2 * π / (q * r * T) := by
    have h1 : (0 : ℝ) < q := by exact_mod_cast hq0
    have h2 : (0 : ℝ) < r := by exact_mod_cast hr
    positivity
  rw [TW0_sum hH S b hb hc ψ]
  exact norm_sum_le _ _

theorem wp8_P0_smul (H : ℝ → ℝ) (b : ℕ → ℝ) (x : ℝ) (r : ℕ) (T : ℝ) (Q : ℕ) :
    P0 H (fun m => x * b m) r T Q = |x| * P0 H b r T Q := by
  unfold P0
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [TW0_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [← Finset.mul_sum]
  ring

theorem wp8_wt_nonneg (g r : ℕ) : 0 ≤ wt g r :=
  mul_nonneg (pow_nonneg (dtau_nonneg 2 g) _) (pow_nonneg (dtau_nonneg 2 r) _)

theorem wp8_bound_factor_nonneg (θ : ℝ) {T : ℝ} (hT : 0 < T) (r Q : ℕ) :
    0 ≤ (r : ℝ) * T * (Q + (Q : ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ)) := by
  have : (0 : ℝ) ≤ (Q : ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ) := by positivity
  positivity

theorem LCU.mono_wp8 {θ : ℝ} {H : ℝ → ℝ} {T : ℝ} {a : ℕ → ℝ} {K K' : ℝ} (h : LCU θ H T a K)
    (hK : K ≤ K') (hT : 0 < T) : LCU θ H T a K' := by
  intro g r Q hg hr hQ hgrQ
  refine le_trans (h g r Q hg hr hQ hgrQ) ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (wp8_wt_nonneg g r))
    (wp8_bound_factor_nonneg θ hT r Q)

theorem wp8_rd_sum_smul {ι : Type*} (S : Finset ι) (sg : ι → ℝ) (b : ι → ℕ → ℝ) (g r : ℕ) :
    rd (fun m => ∑ k ∈ S, sg k * b k m) g r = fun m => ∑ k ∈ S, sg k * rd (b k) g r m := by
  funext m
  unfold rd
  split_ifs
  · rfl
  · simp

theorem LCU.sum_smul_wp8 {θ : ℝ} {H : ℝ → ℝ} (hH : Adm H) {T : ℝ} (hT : 0 < T) {ι : Type*}
    (S : Finset ι) (sg : ι → ℝ) (b : ι → ℕ → ℝ) (K : ι → ℝ)
    (hb : ∀ k ∈ S, ∃ (s : ℕ) (B : ℝ), 0 ≤ B ∧ DB s B (b k))
    (h : ∀ k ∈ S, LCU θ H T (b k) (K k)) :
    LCU θ H T (fun m => ∑ k ∈ S, sg k * b k m) (∑ k ∈ S, |sg k| * K k) := by
  intro g r Q hg hr hQ hgrQ
  rw [wp8_rd_sum_smul]
  refine le_trans (wp8_P0_sum_le hH hT hr Q S (fun k m => sg k * rd (b k) g r m) ?_) ?_
  · intro k hk
    obtain ⟨s, B, hB, hDB⟩ := hb k hk
    exact ⟨s, _, (hDB.rd hB hg r).smul (sg k)⟩
  · rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [wp8_P0_smul]
    have key := h k hk g r Q hg hr hQ hgrQ
    calc |sg k| * P0 H (rd (b k) g r) r T Q
        ≤ |sg k| * (K k * wt g r * (r * T * (Q + (Q : ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ)))) :=
          mul_le_mul_of_nonneg_left key (abs_nonneg _)
      _ = |sg k| * K k * wt g r * (r * T * (Q + (Q : ℝ) ^ (3 / 2 : ℝ) * T ^ (-eps θ))) := by ring

theorem wp8_dconv_sum_smul_right {ι : Type*} (S : Finset ι) (a : ℕ → ℝ) (sg : ι → ℝ)
    (p : ι → ℕ → ℝ) :
    dconv a (fun n => ∑ k ∈ S, sg k * p k n) = fun n => ∑ k ∈ S, sg k * dconv a (p k) n := by
  rw [dconv_sum_right S a (fun k n => sg k * p k n)]
  funext m
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dconv_smul_right]

theorem wp8_forall₂_mem_right {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') : ∀ b ∈ l', ∃ a ∈ l, R a b := by
  induction h with
  | nil => intro b hb; simp at hb
  | cons hab _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hR⟩ := ih b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hR⟩

theorem wp8_one_add_log_pow_le {L : ℝ} (hL : 1 ≤ L) (k : ℕ) : (1 + L) ^ k ≤ 2 ^ k * L ^ k := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by linarith) (by linarith) k

theorem wp8_one_add_log_dvd_le {d g : ℕ} (hd : d ∣ g) (hg : 1 ≤ g) {T : ℝ} (hgT : (g : ℝ) ≤ T) :
    1 + Real.log d ≤ 1 + Real.log T := by
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd hg
  have hdg : (d : ℝ) ≤ g := by exact_mod_cast Nat.le_of_dvd hg hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have := Real.log_le_log hd0 (le_trans hdg hgT)
  linarith

theorem wp8_g_le_T {θ : ℝ} (hθ' : θ < 1 / 2) {T : ℝ} (hT : 1 ≤ T) {g r Q : ℕ} (hr : 1 ≤ r)
    (hQ : 1 ≤ Q) (h : ((g * r * Q : ℕ) : ℝ) ≤ T ^ θ) : (g : ℝ) ≤ T := by
  have hnat : g ≤ g * r * Q := by
    simpa using Nat.mul_le_mul (Nat.mul_le_mul (le_refl g) hr) hQ
  have h1 : (g : ℝ) ≤ ((g * r * Q : ℕ) : ℝ) := by exact_mod_cast hnat
  have h2 : T ^ θ ≤ T := by
    have := Real.rpow_le_rpow_of_exponent_le hT (by linarith : θ ≤ 1)
    rwa [Real.rpow_one] at this
  linarith

end BHB.Arith
end
end Src_BHB_Arith_LCListAux1

section Src_BHB_Arith_LCListAux2

open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction Real

noncomputable section

namespace BHB.Arith

theorem aux2_sum_flatMap {α β : Type*} (xs : List α) (f : α → List β) (φ : β → ℝ) :
    ((xs.flatMap f).map φ).sum = (xs.map (fun a => ((f a).map φ).sum)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

theorem aux2_length_flatMap_le {α β : Type*} (xs : List α) (f : α → List β) (c : ℝ)
    (h : ∀ a ∈ xs, (((f a).length : ℕ) : ℝ) ≤ c) :
    (((xs.flatMap f).length : ℕ) : ℝ) ≤ xs.length * c := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.cast_add, Nat.cast_one]
    have e : ((xs.length : ℝ) + 1) * c = xs.length * c + c := by ring
    rw [e]
    linarith

theorem aux2_dconv_list_sum {β : Type*} (a : ℕ → ℝ) (LL : List β) (φ : β → ℕ → ℝ) (m : ℕ) :
    dconv a (fun m => (LL.map (fun L => φ L m)).sum) m
      = (LL.map (fun L => dconv a (φ L) m)).sum := by
  induction LL with
  | nil => simp [dconv]
  | cons L LL ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    exact congrFun (dconv_add_right a (φ L) (fun m => (LL.map (fun L => φ L m)).sum)) m

theorem aux2_rd_convL_list (l : List (ℕ → ℝ)) : ∀ (g r : ℕ), 1 ≤ g →
    ∃ LL : List (List (ℕ → ℝ)), (((LL.length : ℕ) : ℝ) ≤ dtau 2 g ^ l.length) ∧
      (∀ m, rd (convL l) g r m = (LL.map (fun L => convL L m)).sum) ∧
      ∀ L ∈ LL, List.Forall₂
        (fun f f' => ∃ g₁ D : ℕ, g₁ ∣ g ∧ D ∣ r * g ∧ f' = rd f g₁ D) l L := by
  induction l with
  | nil =>
    intro g r hg
    have hrd := rd_delta hg r
    by_cases h1 : g = 1
    · refine ⟨[[]], by simp, fun m => ?_, ?_⟩
      · have := congrFun hrd m
        rw [if_pos h1] at this
        show rd delta g r m = _
        rw [this]
        simp [convL]
      · intro L hL
        rw [List.mem_singleton] at hL
        subst hL
        exact List.Forall₂.nil
    · refine ⟨[], by simp, fun m => ?_, by simp⟩
      have := congrFun hrd m
      rw [if_neg h1] at this
      show rd delta g r m = _
      rw [this]
      simp
  | cons f l ih =>
    intro g r hg
    have hg0 : g ≠ 0 := by omega
    have key : ∀ g₁ : ℕ, ∃ LL : List (List (ℕ → ℝ)), g₁ ∈ g.divisors →
        ((((LL.length : ℕ) : ℝ) ≤ dtau 2 (g / g₁) ^ l.length) ∧
        (∀ m, rd (convL l) (g / g₁) r m = (LL.map (fun L => convL L m)).sum) ∧
        ∀ L ∈ LL, List.Forall₂
          (fun f f' => ∃ g₂ D : ℕ, g₂ ∣ g / g₁ ∧ D ∣ r * (g / g₁) ∧ f' = rd f g₂ D) l L) := by
      intro g₁
      by_cases hg₁ : g₁ ∈ g.divisors
      · have hdvd := (Nat.mem_divisors.mp hg₁).1
        have h1 : 1 ≤ g / g₁ :=
          Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (Nat.pos_of_dvd_of_pos hdvd (by omega))
        obtain ⟨LL, h⟩ := ih (g / g₁) r h1
        exact ⟨LL, fun _ => h⟩
      · exact ⟨[], fun h => absurd h hg₁⟩
    choose LLf hLLf using key
    refine ⟨g.divisors.toList.flatMap
      (fun g₁ => (LLf g₁).map (fun L => rd f g₁ (r * (g / g₁)) :: L)), ?_, ?_, ?_⟩
    · have h := aux2_length_flatMap_le g.divisors.toList
        (fun g₁ => (LLf g₁).map (fun L => rd f g₁ (r * (g / g₁)) :: L)) (dtau 2 g ^ l.length) ?_
      · rw [Finset.length_toList, ← dtau_two] at h
        rw [List.length_cons, pow_succ']
        exact h
      · intro g₁ hg₁
        rw [Finset.mem_toList] at hg₁
        rw [List.length_map]
        refine le_trans (hLLf g₁ hg₁).1 ?_
        exact pow_le_pow_left₀ (dtau_nonneg _ _)
          (dtau_dvd_le (by norm_num) (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hg₁).1) hg0) _
    · intro m
      rw [aux2_sum_flatMap, Finset.sum_map_toList]
      have h := congrFun (rd_dconv f (convL l) hg r) m
      show rd (dconv f (convL l)) g r m = _
      rw [h]
      refine Finset.sum_congr rfl fun g₁ hg₁ => ?_
      rw [List.map_map]
      have h2 : rd (convL l) (g / g₁) r = fun m => ((LLf g₁).map (fun L => convL L m)).sum :=
        funext (hLLf g₁ hg₁).2.1
      rw [h2]
      exact aux2_dconv_list_sum _ _ convL m
    · intro L hL
      rw [List.mem_flatMap] at hL
      obtain ⟨g₁, hg₁, hL⟩ := hL
      rw [Finset.mem_toList] at hg₁
      rw [List.mem_map] at hL
      obtain ⟨L₀, hL₀, rfl⟩ := hL
      have hdvd := (Nat.mem_divisors.mp hg₁).1
      have hdvd' : g / g₁ ∣ g := Nat.div_dvd_of_dvd hdvd
      refine List.Forall₂.cons ⟨g₁, r * (g / g₁), hdvd, Nat.mul_dvd_mul_left r hdvd', rfl⟩ ?_
      refine List.Forall₂.imp ?_ ((hLLf g₁ hg₁).2.2 L₀ hL₀)
      rintro a b ⟨g₂, D, h1, h2, h3⟩
      exact ⟨g₂, D, h1.trans hdvd', h2.trans (Nat.mul_dvd_mul_left r hdvd'), h3⟩

theorem rd_convL_aux (l : List (ℕ → ℝ)) {g : ℕ} (hg : 1 ≤ g) {r : ℕ} (hr : 1 ≤ r) :
    ∃ (n : ℕ) (L' : Fin n → List (ℕ → ℝ)), (n : ℝ) ≤ dtau 2 g ^ l.length ∧
      rd (convL l) g r = (fun m => ∑ t : Fin n, convL (L' t) m) ∧
      ∀ t, List.Forall₂
        (fun f f' => ∃ g₁ D : ℕ, g₁ ∣ g ∧ D ∣ r * g ∧ f' = rd f g₁ D) l (L' t) := by
  obtain ⟨LL, h1, h2, h3⟩ := aux2_rd_convL_list l g r hg
  refine ⟨LL.length, fun t => LL[t.1], h1, ?_, fun t => h3 _ (List.getElem_mem _)⟩
  funext m
  rw [h2 m]
  exact (Fin.sum_univ_fun_getElem LL (fun L => convL L m)).symm

def aux2_mu (n : ℕ) : ℝ := ((ArithmeticFunction.moebius n : ℤ) : ℝ)

def aux2_ml (a : ℕ → ℝ) (n : ℕ) : ℝ := a n * Real.log n

def aux2_afCut (X : ℝ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨cut X f, by simp [cut]⟩

def aux2_afCutgt (X : ℝ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨cutgt X f, by simp [cutgt]⟩

theorem aux2_coe_afCut (X : ℝ) (f : ArithmeticFunction ℝ) :
    (⇑(aux2_afCut X f) : ℕ → ℝ) = cut X ⇑f := rfl

theorem aux2_coe_afCutgt (X : ℝ) (f : ArithmeticFunction ℝ) :
    (⇑(aux2_afCutgt X f) : ℕ → ℝ) = cutgt X ⇑f := rfl

theorem aux2_coe_mul (f g : ArithmeticFunction ℝ) : (⇑(f * g) : ℕ → ℝ) = dconv ⇑f ⇑g := by
  funext n
  rw [ArithmeticFunction.mul_apply]
  rfl

theorem aux2_afCut_add (X : ℝ) (f : ArithmeticFunction ℝ) :
    aux2_afCut X f + aux2_afCutgt X f = f := by
  ext n
  rw [ArithmeticFunction.add_apply]
  exact congrFun (cut_add_cutgt X ⇑f) n

theorem aux2_coe_vonMangoldt : (⇑ArithmeticFunction.vonMangoldt : ℕ → ℝ) = vm 0 := by
  funext n
  simp [vm]

theorem aux2_coe_zeta :
    (⇑((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) : ℕ → ℝ)
      = lg 0 := by
  funext n
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
  unfold lg
  split_ifs <;> simp

theorem aux2_coe_log : (⇑ArithmeticFunction.log : ℕ → ℝ) = lg 1 := by
  funext n
  rw [ArithmeticFunction.log_apply]
  unfold lg
  split_ifs with h
  · simp [h]
  · simp

theorem aux2_coe_moebius :
    (⇑((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) : ℕ → ℝ)
      = aux2_mu := by
  funext n
  rfl

theorem aux2_vaughan_ring {R : Type*} [CommRing R] (Lam Lam1 Lam2 mu mu1 mu2 lg' z : R)
    (h1 : mu * z = 1) (h2 : Lam * z = lg') (h3 : mu1 + mu2 = mu) (h4 : Lam1 + Lam2 = Lam) :
    Lam + mu1 * (Lam1 * z) = Lam1 + mu1 * lg' + mu2 * z * Lam2 := by
  linear_combination (mu1 * z - 1) * h4 - Lam2 * h1 - z * Lam2 * h3 + mu1 * h2

theorem aux2_vaughan0 (X : ℝ) (m : ℕ) :
    vm 0 m = cut X (vm 0) m + dconv (cut X aux2_mu) (lg 1) m
      - dconv (cut X aux2_mu) (dconv (cut X (vm 0)) (lg 0)) m
      + dconv (dconv (cutgt X aux2_mu) (lg 0)) (cutgt X (vm 0)) m := by
  have hid := aux2_vaughan_ring ArithmeticFunction.vonMangoldt
    (aux2_afCut X ArithmeticFunction.vonMangoldt) (aux2_afCutgt X ArithmeticFunction.vonMangoldt)
    ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ)
    (aux2_afCut X ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ))
    (aux2_afCutgt X ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ))
    ArithmeticFunction.log
    ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ)
    ArithmeticFunction.coe_moebius_mul_coe_zeta ArithmeticFunction.vonMangoldt_mul_zeta
    (aux2_afCut_add X _) (aux2_afCut_add X _)
  have h := DFunLike.congr_fun hid m
  simp only [ArithmeticFunction.add_apply, aux2_coe_mul, aux2_coe_afCut, aux2_coe_afCutgt,
    aux2_coe_vonMangoldt, aux2_coe_zeta, aux2_coe_log, aux2_coe_moebius] at h
  linarith

theorem aux2_ml_dconv (a b : ℕ → ℝ) (n : ℕ) :
    aux2_ml (dconv a b) n = dconv (aux2_ml a) b n + dconv a (aux2_ml b) n := by
  simp only [aux2_ml, dconv]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hmul, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  have h1 : (x.1 : ℝ) ≠ 0 := by
    exact_mod_cast left_ne_zero_of_mul (hmul ▸ hn)
  have h2 : (x.2 : ℝ) ≠ 0 := by
    exact_mod_cast right_ne_zero_of_mul (hmul ▸ hn)
  rw [← hmul, Nat.cast_mul, Real.log_mul h1 h2]
  ring

theorem aux2_ml_cut (X : ℝ) (a : ℕ → ℝ) : aux2_ml (cut X a) = cut X (aux2_ml a) := by
  funext n
  simp only [aux2_ml, cut]
  split_ifs
  · rfl
  · rw [zero_mul]

theorem aux2_ml_cutgt (X : ℝ) (a : ℕ → ℝ) : aux2_ml (cutgt X a) = cutgt X (aux2_ml a) := by
  funext n
  simp only [aux2_ml, cutgt]
  split_ifs
  · rfl
  · rw [zero_mul]

theorem aux2_ml_vm0 : aux2_ml (vm 0) = vm 1 := by
  funext n
  simp [aux2_ml, vm]

theorem aux2_ml_lg (i : ℕ) : aux2_ml (lg i) = lg (i + 1) := by
  funext n
  simp only [aux2_ml, lg]
  split_ifs
  · rw [zero_mul]
  · rw [pow_succ]

theorem aux2_vaughan1 (X : ℝ) (m : ℕ) :
    vm 1 m = cut X (vm 1) m + dconv (cut X (aux2_ml aux2_mu)) (lg 1) m
      + dconv (cut X aux2_mu) (lg 2) m
      - dconv (cut X (aux2_ml aux2_mu)) (dconv (cut X (vm 0)) (lg 0)) m
      - dconv (cut X aux2_mu) (dconv (cut X (vm 1)) (lg 0)) m
      - dconv (cut X aux2_mu) (dconv (cut X (vm 0)) (lg 1)) m
      + dconv (aux2_ml (dconv (cutgt X aux2_mu) (lg 0))) (cutgt X (vm 0)) m
      + dconv (dconv (cutgt X aux2_mu) (lg 0)) (cutgt X (vm 1)) m := by
  have key := congrArg (fun x : ℝ => x * Real.log m) (aux2_vaughan0 X m)
  simp only [add_mul, sub_mul] at key
  have t0 : vm 0 m * Real.log m = vm 1 m := by
    have h : aux2_ml (vm 0) m = vm 1 m := by rw [aux2_ml_vm0]
    exact h
  have t1 : cut X (vm 0) m * Real.log m = cut X (vm 1) m := by
    have h : aux2_ml (cut X (vm 0)) m = cut X (vm 1) m := by rw [aux2_ml_cut, aux2_ml_vm0]
    exact h
  have t2 : dconv (cut X aux2_mu) (lg 1) m * Real.log m
      = dconv (cut X (aux2_ml aux2_mu)) (lg 1) m + dconv (cut X aux2_mu) (lg 2) m := by
    have h := aux2_ml_dconv (cut X aux2_mu) (lg 1) m
    rw [aux2_ml_cut, aux2_ml_lg] at h
    exact h
  have t3 : dconv (cut X aux2_mu) (dconv (cut X (vm 0)) (lg 0)) m * Real.log m
      = dconv (cut X (aux2_ml aux2_mu)) (dconv (cut X (vm 0)) (lg 0)) m
        + (dconv (cut X aux2_mu) (dconv (cut X (vm 1)) (lg 0)) m
          + dconv (cut X aux2_mu) (dconv (cut X (vm 0)) (lg 1)) m) := by
    have h := aux2_ml_dconv (cut X aux2_mu) (dconv (cut X (vm 0)) (lg 0)) m
    have h' : aux2_ml (dconv (cut X (vm 0)) (lg 0))
        = fun n => dconv (cut X (vm 1)) (lg 0) n + dconv (cut X (vm 0)) (lg 1) n := by
      funext n
      rw [aux2_ml_dconv, aux2_ml_cut, aux2_ml_vm0, aux2_ml_lg]
    rw [h', dconv_add_right, aux2_ml_cut] at h
    exact h
  have t4 : dconv (dconv (cutgt X aux2_mu) (lg 0)) (cutgt X (vm 0)) m * Real.log m
      = dconv (aux2_ml (dconv (cutgt X aux2_mu) (lg 0))) (cutgt X (vm 0)) m
        + dconv (dconv (cutgt X aux2_mu) (lg 0)) (cutgt X (vm 1)) m := by
    have h := aux2_ml_dconv (dconv (cutgt X aux2_mu) (lg 0)) (cutgt X (vm 0)) m
    rw [aux2_ml_cutgt, aux2_ml_vm0] at h
    exact h
  linarith

theorem aux2_DB_of_le_dtau {a : ℕ → ℝ} (h : ∀ n, |a n| ≤ dtau 2 n) :
    DB 2 1 a ∧ DB 2 1 (aux2_ml a) := by
  have key : ∀ n : ℕ, 0 ≤ Real.log n := fun n => Real.log_natCast_nonneg n
  constructor
  · intro n
    have h1 := h n
    have h2 := dtau_nonneg 2 n
    have h3 : (1 : ℝ) ≤ (1 + Real.log n) ^ 2 := by nlinarith [key n]
    have h4 := mul_le_mul_of_nonneg_right h3 h2
    linarith
  · intro n
    have h1 := h n
    have h2 := dtau_nonneg 2 n
    have h3 : Real.log n ≤ (1 + Real.log n) ^ 2 := by nlinarith [key n]
    have h4 := mul_le_mul_of_nonneg_right h3 h2
    have h5 := mul_le_mul_of_nonneg_right h1 (key n)
    show |a n * Real.log n| ≤ _
    rw [abs_mul, abs_of_nonneg (key n)]
    linarith

theorem aux2_abs_mu_le_one (n : ℕ) : |aux2_mu n| ≤ 1 := by
  unfold aux2_mu
  rw [← Int.cast_abs]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

theorem aux2_abs_mu_le_dtau (n : ℕ) : |aux2_mu n| ≤ dtau 2 n := by
  by_cases hn : n = 0
  · subst hn
    simp [aux2_mu, dtau_zero_right]
  · exact le_trans (aux2_abs_mu_le_one n) (one_le_dtau (by norm_num) hn)

theorem aux2_abs_dconv_le {a b : ℕ → ℝ} (ha : ∀ n, |a n| ≤ 1) (hb : ∀ n, |b n| ≤ 1) (n : ℕ) :
    |dconv a b n| ≤ dtau 2 n := by
  unfold dconv
  calc |∑ d ∈ n.divisorsAntidiagonal, a d.1 * b d.2|
      ≤ ∑ d ∈ n.divisorsAntidiagonal, |a d.1 * b d.2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ n.divisorsAntidiagonal, (1 : ℝ) := Finset.sum_le_sum fun d _ => by
        rw [abs_mul]
        exact mul_le_one₀ (ha _) (abs_nonneg _) (hb _)
    _ = dtau 2 n := by
        rw [Nat.sum_divisorsAntidiagonal (fun _ _ => (1 : ℝ)), dtau_two]
        simp

theorem aux2_abs_cutgt_le (X : ℝ) {a : ℕ → ℝ} (ha : ∀ n, |a n| ≤ 1) (n : ℕ) :
    |cutgt X a n| ≤ 1 := by
  unfold cutgt
  split_ifs
  · exact ha n
  · simp

theorem aux2_lg_zero_right (i : ℕ) : lg i 0 = 0 := by
  simp [lg]

theorem aux2_abs_lg_zero_le (n : ℕ) : |lg 0 n| ≤ 1 := by
  unfold lg
  split_ifs <;> simp

theorem aux2_SuppGt_ml {X : ℝ} {a : ℕ → ℝ} (h : SuppGt X a) : SuppGt X (aux2_ml a) := by
  intro n hn
  simp [aux2_ml, h n hn]

theorem aux2_convL_one {a : ℕ → ℝ} (ha : a 0 = 0) : convL [a] = a := by
  show dconv a delta = a
  exact dconv_delta ha

theorem aux2_convL_two (a : ℕ → ℝ) {b : ℕ → ℝ} (hb : b 0 = 0) : convL [a, b] = dconv a b := by
  show dconv a (dconv b delta) = _
  rw [dconv_delta hb]

theorem aux2_convL_three (a b : ℕ → ℝ) {c : ℕ → ℝ} (hc : c 0 = 0) :
    convL [a, b, c] = dconv a (dconv b c) := by
  show dconv a (dconv b (dconv c delta)) = _
  rw [dconv_delta hc]

theorem aux2_forall1 {P : (ℕ → ℝ) → Prop} {a : ℕ → ℝ} (ha : P a) : ∀ f ∈ [a], P f := by
  intro f hf
  rw [List.mem_singleton] at hf
  subst hf
  exact ha

theorem aux2_forall2 {P : (ℕ → ℝ) → Prop} {a b : ℕ → ℝ} (ha : P a) (hb : P b) :
    ∀ f ∈ [a, b], P f := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact ha
  · exact aux2_forall1 hb f hf

theorem aux2_forall3 {P : (ℕ → ℝ) → Prop} {a b c : ℕ → ℝ} (ha : P a) (hb : P b) (hc : P c) :
    ∀ f ∈ [a, b, c], P f := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact ha
  · exact aux2_forall2 hb hc f hf

theorem vaughan_aux {T : ℝ} (hT : 1 ≤ T) {j : ℕ} (hj : j ≤ 1) :
    ∃ (n : ℕ) (p : Fin n → ℕ → ℝ) (sg : Fin n → ℝ), n ≤ 8 ∧ (∀ k, |sg k| ≤ 1) ∧
      vm j = (fun m => ∑ k : Fin n, sg k * p k m) ∧
      ∀ k, (∃ l : List (ℕ → ℝ), l.length ≤ 3 ∧
              (∀ f ∈ l, (DB 2 1 f ∧ SuppLe (Real.sqrt T) f) ∨ ∃ i : ℕ, i ≤ 2 ∧ f = lg i) ∧
              p k = convL l) ∨
           (∃ E M : ℕ → ℝ, DB 2 1 E ∧ DB 2 1 M ∧ SuppGt (Real.sqrt T) E ∧
              SuppGt (Real.sqrt T) M ∧ p k = dconv E M) := by
  generalize Real.sqrt T = X

  have hv0 : DB 2 1 (vm 0) := DB_vm (by norm_num)
  have hv1 : DB 2 1 (vm 1) := DB_vm (by norm_num)
  have hμ := aux2_DB_of_le_dtau aux2_abs_mu_le_dtau
  have hE := aux2_DB_of_le_dtau
    (aux2_abs_dconv_le (aux2_abs_cutgt_le X aux2_abs_mu_le_one) aux2_abs_lg_zero_le)
  have hEs : SuppGt X (dconv (cutgt X aux2_mu) (lg 0)) := suppGt_dconv_left (SuppGt_cutgt X _) _
  have hEs' := aux2_SuppGt_ml hEs
  have aΛ : (DB 2 1 (cut X (vm 0)) ∧ SuppLe X (cut X (vm 0))) ∨
      ∃ i : ℕ, i ≤ 2 ∧ cut X (vm 0) = lg i :=
    Or.inl ⟨hv0.cut zero_le_one X, SuppLe_cut X _⟩
  have aΛ' : (DB 2 1 (cut X (vm 1)) ∧ SuppLe X (cut X (vm 1))) ∨
      ∃ i : ℕ, i ≤ 2 ∧ cut X (vm 1) = lg i :=
    Or.inl ⟨hv1.cut zero_le_one X, SuppLe_cut X _⟩
  have aμ : (DB 2 1 (cut X aux2_mu) ∧ SuppLe X (cut X aux2_mu)) ∨
      ∃ i : ℕ, i ≤ 2 ∧ cut X aux2_mu = lg i :=
    Or.inl ⟨hμ.1.cut zero_le_one X, SuppLe_cut X _⟩
  have aμ' : (DB 2 1 (cut X (aux2_ml aux2_mu)) ∧ SuppLe X (cut X (aux2_ml aux2_mu))) ∨
      ∃ i : ℕ, i ≤ 2 ∧ cut X (aux2_ml aux2_mu) = lg i :=
    Or.inl ⟨hμ.2.cut zero_le_one X, SuppLe_cut X _⟩
  have al : ∀ i : ℕ, i ≤ 2 → ((DB 2 1 (lg i) ∧ SuppLe X (lg i)) ∨
      ∃ i' : ℕ, i' ≤ 2 ∧ lg i = lg i') := fun i hi => Or.inr ⟨i, hi, rfl⟩
  have hM : DB 2 1 (cutgt X (vm 0)) := hv0.cutgt zero_le_one X
  have hM' : DB 2 1 (cutgt X (vm 1)) := hv1.cutgt zero_le_one X
  have z0 : cut X (vm 0) 0 = 0 := (hv0.cut zero_le_one X).zero
  have z1 : cut X (vm 1) 0 = 0 := (hv1.cut zero_le_one X).zero
  interval_cases j
  · refine ⟨4, ![convL [cut X (vm 0)], convL [cut X aux2_mu, lg 1],
        convL [cut X aux2_mu, cut X (vm 0), lg 0],
        dconv (dconv (cutgt X aux2_mu) (lg 0)) (cutgt X (vm 0))],
      ![1, 1, -1, 1], by norm_num, ?_, ?_, ?_⟩
    · intro k
      fin_cases k <;> simp
    · funext m
      rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [aux2_convL_one z0, aux2_convL_two _ (aux2_lg_zero_right 1),
        aux2_convL_three _ _ (aux2_lg_zero_right 0)]
      linarith [aux2_vaughan0 X m]
    · intro k
      fin_cases k
      · exact Or.inl ⟨_, by simp, aux2_forall1 aΛ, rfl⟩
      · exact Or.inl ⟨_, by simp, aux2_forall2 aμ (al 1 (by norm_num)), rfl⟩
      · exact Or.inl ⟨_, by simp, aux2_forall3 aμ aΛ (al 0 (by norm_num)), rfl⟩
      · exact Or.inr ⟨_, _, hE.1, hM, hEs, SuppGt_cutgt X _, rfl⟩
  · refine ⟨8, ![convL [cut X (vm 1)], convL [cut X (aux2_ml aux2_mu), lg 1],
        convL [cut X aux2_mu, lg 2],
        convL [cut X (aux2_ml aux2_mu), cut X (vm 0), lg 0],
        convL [cut X aux2_mu, cut X (vm 1), lg 0],
        convL [cut X aux2_mu, cut X (vm 0), lg 1],
        dconv (aux2_ml (dconv (cutgt X aux2_mu) (lg 0))) (cutgt X (vm 0)),
        dconv (dconv (cutgt X aux2_mu) (lg 0)) (cutgt X (vm 1))],
      ![1, 1, 1, -1, -1, -1, 1, 1], le_refl _, ?_, ?_, ?_⟩
    · intro k
      fin_cases k <;> simp
    · funext m
      rw [Fin.sum_univ_eight]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [aux2_convL_one z1, aux2_convL_two _ (aux2_lg_zero_right 1),
        aux2_convL_two _ (aux2_lg_zero_right 2), aux2_convL_three _ _ (aux2_lg_zero_right 0),
        aux2_convL_three _ _ (aux2_lg_zero_right 0), aux2_convL_three _ _ (aux2_lg_zero_right 1)]
      linarith [aux2_vaughan1 X m]
    · intro k
      fin_cases k
      · exact Or.inl ⟨_, by simp, aux2_forall1 aΛ', rfl⟩
      · exact Or.inl ⟨_, by simp, aux2_forall2 aμ' (al 1 (by norm_num)), rfl⟩
      · exact Or.inl ⟨_, by simp, aux2_forall2 aμ (al 2 (by norm_num)), rfl⟩
      · exact Or.inl ⟨_, by simp, aux2_forall3 aμ' aΛ (al 0 (by norm_num)), rfl⟩
      · exact Or.inl ⟨_, by simp, aux2_forall3 aμ aΛ' (al 0 (by norm_num)), rfl⟩
      · exact Or.inl ⟨_, by simp, aux2_forall3 aμ aΛ (al 1 (by norm_num)), rfl⟩
      · exact Or.inr ⟨_, _, hE.2, hM, hEs', SuppGt_cutgt X _, rfl⟩
      · exact Or.inr ⟨_, _, hE.1, hM', hEs, SuppGt_cutgt X _, rfl⟩

end BHB.Arith
end
end Src_BHB_Arith_LCListAux2
