/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FiniteCoreGuard
import RitzInteger

namespace FortyBoxRitzSound
open BigOperators FortyBoxCoreGuard FortyBoxRitzInt

theorem nearest_error (a b : Int) (hb : 0<b) :
    |2*b*nearest a b-2*a| ≤ b := by
  have hp : 0<2*b := by omega
  have hm := Int.emod_add_mul_ediv (2*a+b) (2*b)
  have h0 := Int.emod_nonneg (2*a+b) hp.ne'
  have h1 := Int.emod_lt_of_pos (2*a+b) hp
  rw [abs_le]
  unfold nearest
  constructor <;> omega

theorem cell_bound {ι : Type*} [Fintype ι] (e : ι → ι → ℝ) (u : ℝ)
    (cell : ∀ i j, |e i j| ≤ u) (i : ι) : rowNorm e i ≤ (Fintype.card ι : ℝ)*u := by
  unfold rowNorm
  calc
    (∑ j, |e i j|) ≤ ∑ _j : ι, u := Finset.sum_le_sum fun j _ => cell i j
    _ = _ := by simp [nsmul_eq_mul]

/-- Round the full joint block. Adding one shared uniform diagonal preserves
positivity without an inverse or a condition-number assumption. -/
theorem joint_round {ι : Type*} [Fintype ι] (j e : ι → ι → ℝ)
    (joint : ∀ x,0≤quad j x) (sym : ∀ i k,e i k=e k i)
    (tol : ℝ) (entries : ∀ i k, |e i k| ≤ tol) (x : ι → ℝ) :
    0 ≤ quad j x + quad e x + ((Fintype.card ι:ℝ)*tol)*∑ i,(x i)^2 := by
  have h := row_guard e sym _ (cell_bound e tol entries) x
  linarith only [joint x,h]

/-- Evaluate the perturbed positive joint Gram on the arbitrary fitted detector
coefficients paired with a word test vector. -/
theorem fit_lower (s g c clip eps vv : ℝ)
    (joint : 0 ≤ g-2*c+(s-clip)+eps*vv) :
    clip+2*c-g-eps*vv ≤ s := by linarith

set_option exponentiation.threshold 2048 in
theorem normalization_allowance :
    (1661:ℚ)/(2*2^60)+1661/(2*2^120)+1879/2^640 < 1661/2^60 := by norm_num

end FortyBoxRitzSound
