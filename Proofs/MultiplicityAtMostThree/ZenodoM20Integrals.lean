-- Publication contact: Michael Devine | mike@circumjovial.com | https://circumjovial.com
import ZenodoM20Moments

namespace ZenodoM20

open MeasureTheory

private theorem sums_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    sums f n = ∑ j ∈ Finset.range n, f j := (sums_eq f n).trans (Fin.sum_univ_eq_sum_range f n)

/-- The rational polynomial formula equals the actual signed interval integral,
for any two rational endpoints, monomial order and taper degree. -/
theorem binIntegral_interval (k d : ℕ) (l u : ℚ) :
    (∫ x in (l : ℝ)..(u : ℝ), x^k*((1-x/(h : ℝ))/(h : ℝ))^d) =
      (binIntegral k l u d : ℝ) := by
  let c (j : ℕ) : ℝ := (-1 : ℝ)^j * (d.choose j : ℝ) / (h : ℝ)^(d+j)
  have poly (x : ℝ) : x^k*((1-x/(h : ℝ))/(h : ℝ))^d =
      ∑ j ∈ Finset.range (d+1), c j*x^(k+j) := by
    rw [show (1-x/(h : ℝ))/(h : ℝ) = (h : ℝ)⁻¹ * ((-1*x*(h : ℝ)⁻¹)+1) by ring,
      mul_pow, add_pow, ← mul_assoc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [c, one_pow, mul_one, mul_pow, pow_add, div_eq_mul_inv, mul_inv_rev, ← inv_pow]
    ring
  simp_rw [poly]
  rw [intervalIntegral.integral_finsetSum (fun j _ =>
    (show Continuous (fun x : ℝ => c j*x^(k+j)) by fun_prop).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul, integral_pow]
  unfold binIntegral
  rw [sums_range]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  dsimp [c]
  ring

/-- On the trimmed bin, the second taper is the usual mollifier polynomial. -/
theorem cutoffPower_interval (d : ℕ) (l u : ℚ) :
    (∫ x in (l : ℝ)..(u : ℝ), (1-x/(theta : ℝ))^d*((1-x/(h : ℝ))/(h : ℝ))) =
      (cutoffPower d l u : ℝ) := by
  let c (j : ℕ) : ℝ := (-1 : ℝ)^j * (d.choose j : ℝ) / (theta : ℝ)^j
  let w (x : ℝ) := (1-x/(h : ℝ))/(h : ℝ)
  have poly (x : ℝ) : (1-x/(theta : ℝ))^d*w x =
      ∑ j ∈ Finset.range (d+1), c j*(x^j*w x) := by
    rw [show 1-x/(theta : ℝ) = (-1*x*(theta : ℝ)⁻¹)+1 by ring, add_pow, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    simp only [c, one_pow, mul_one, mul_pow, div_eq_mul_inv, ← inv_pow]
    ring
  change (∫ x in (l : ℝ)..(u : ℝ), (1-x/(theta : ℝ))^d*w x) = _
  simp_rw [poly]
  rw [intervalIntegral.integral_finsetSum (fun j _ =>
    (show Continuous (fun x : ℝ => c j*(x^j*w x)) by dsimp [w]; fun_prop).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul]
  unfold cutoffPower
  rw [sums_range]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  have hj := binIntegral_interval j 1 l u
  simp [c, w, ← hj]

/-- Real bin integral of the reflected kernel. The second integral terminates
at the smaller of theta and the right bin endpoint. -/
theorem reflected_interval (i j : ℕ) :
    let m := deriv i
    let d := degree i
    let l := lo j
    let u := hi j
    let M : ℝ := 1/((m+1 : ℕ) : ℝ)
    let I : ℝ := (theta : ℝ)/((d+1 : ℕ) : ℝ)
    let w := fun x : ℝ => (1-x/(h : ℝ))/(h : ℝ)
    (reflected i j : ℝ) = (-1 : ℝ)^(m-1) *
      ((∫ x in (l : ℝ)..(u : ℝ), ((M+I)-(1+I)*x^m-M*x^(m+1))*w x) -
       (if l < theta then ∫ x in (l : ℝ)..((min u theta : ℚ) : ℝ),
          (M*(1-x/(theta : ℝ))^d+I*(1-x/(theta : ℝ))^(d+1))*w x else 0)) := by
  dsimp only
  let m := deriv i
  let d := degree i
  let l := lo j
  let u := hi j
  let M : ℝ := 1/((m+1 : ℕ) : ℝ)
  let I : ℝ := (theta : ℝ)/((d+1 : ℕ) : ℝ)
  let w := fun x : ℝ => (1-x/(h : ℝ))/(h : ℝ)
  have mon (k : ℕ) : (∫ x in (l : ℝ)..(u : ℝ), x^k*w x) = (binIntegral k l u 1 : ℝ) := by
    simpa [w] using binIntegral_interval k 1 l u
  have mon0 : (∫ x in (l : ℝ)..(u : ℝ), w x) = (binIntegral 0 l u 1 : ℝ) := by
    simpa using mon 0
  have cut (k : ℕ) : (∫ x in (l : ℝ)..((min u theta : ℚ) : ℝ), (1-x/(theta : ℝ))^k*w x) =
      (cutoffPower k l (min u theta) : ℝ) := cutoffPower_interval k l (min u theta)
  have main : (∫ x in (l : ℝ)..(u : ℝ), ((M+I)-(1+I)*x^m-M*x^(m+1))*w x) =
      (M+I)*(binIntegral 0 l u 1 : ℝ) - (1+I)*(binIntegral m l u 1 : ℝ) - M*(binIntegral (m+1) l u 1 : ℝ) := by
    simp only [sub_mul, mul_assoc]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub]
    · simp only [intervalIntegral.integral_const_mul, mon, mon0]
    all_goals apply Continuous.intervalIntegrable; dsimp [w]; fun_prop
  have trim : (∫ x in (l : ℝ)..((min u theta : ℚ) : ℝ),
      (M*(1-x/(theta : ℝ))^d+I*(1-x/(theta : ℝ))^(d+1))*w x) =
      M*(cutoffPower d l (min u theta) : ℝ) + I*(cutoffPower (d+1) l (min u theta) : ℝ) := by
    simp only [add_mul, mul_assoc]
    rw [intervalIntegral.integral_add]
    · simp only [intervalIntegral.integral_const_mul, cut]
    all_goals apply Continuous.intervalIntegrable; dsimp [w]; fun_prop
  change (reflected i j : ℝ) = (-1 : ℝ)^(m-1) *
    ((∫ x in (l : ℝ)..(u : ℝ), ((M+I)-(1+I)*x^m-M*x^(m+1))*w x) -
     (if l < theta then ∫ x in (l : ℝ)..((min u theta : ℚ) : ℝ),
        (M*(1-x/(theta : ℝ))^d+I*(1-x/(theta : ℝ))^(d+1))*w x else 0))
  rw [main, trim]
  unfold reflected
  dsimp only
  by_cases hh : l < theta
  · have ht : lo j < theta := hh
    simp only [hh, ht, ite_true]
    push_cast
    dsimp [M, I, m, d, l, u]
    push_cast
    ring
  · have ht : ¬lo j < theta := hh
    simp only [hh, ht, ite_false]
    push_cast
    dsimp [M, I, m, d, l, u]
    push_cast
    ring

end ZenodoM20
