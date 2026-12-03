-- Publication contact: Michael Devine | mike@circumjovial.com | https://circumjovial.com
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

noncomputable section

namespace ZeroMultiplicity.Reflected

open Complex Set
open scoped Topology

def ex (c a : ℂ) : ℂ := Complex.exp (c * a)

def exSlope (c : ℂ) : ℂ → ℂ := dslope (ex c) 0

private theorem ex_diff (c : ℂ) : Differentiable ℂ (ex c) := by
  unfold ex
  fun_prop

private theorem slope_diff (c : ℂ) : Differentiable ℂ (exSlope c) :=
  differentiableOn_univ.mp ((Complex.differentiableOn_dslope (s := Set.univ)
    (c := (0 : ℂ)) Filter.univ_mem).mpr (ex_diff c).differentiableOn)

theorem mul_exSlope (c a : ℂ) : a * exSlope c a = ex c a - 1 := by
  simpa [exSlope, ex, smul_eq_mul] using sub_smul_dslope (ex c) 0 a

theorem exSlope_of_ne {a : ℂ} (ha : a ≠ 0) (c : ℂ) :
    exSlope c a = (ex c a - 1) / a := by
  apply (eq_div_iff ha).mpr
  rw [mul_comm]
  exact mul_exSlope c a

theorem jet_ex (c : ℂ) (j : ℕ) : iteratedDeriv j (ex c) 0 = c ^ j := by
  change iteratedDeriv j (fun s : ℂ => Complex.exp (c * s)) 0 = _
  rw [iteratedDeriv_cexp_const_mul]
  simp

/-- The removable divided difference at the origin has the exponential coefficients
with one more derivative, divided by the new derivative order. -/
theorem jet_exSlope (c : ℂ) (j : ℕ) :
    iteratedDeriv j (exSlope c) 0 = c ^ (j + 1) / (j + 1 : ℕ) := by
  have prod : (id * exSlope c : ℂ → ℂ) = (fun a => ex c a - 1) :=
    funext (mul_exSlope c)
  have eq := congrArg (fun f : ℂ → ℂ => iteratedDeriv (j + 1) f 0) prod
  change iteratedDeriv (j+1) (id * exSlope c) 0 =
    iteratedDeriv (j+1) (fun a : ℂ => ex c a - 1) 0 at eq
  rw [iteratedDeriv_mul contDiffAt_id (slope_diff c).contDiff.contDiffAt] at eq
  have he : iteratedDeriv (j+1) (fun a : ℂ => ex c a - 1) 0 =
      c ^ (j+1) := by
    have hswap : (fun a : ℂ => ex c a - 1) = (fun a => -1 + ex c a) := by
      funext a; ring
    rw [hswap, iteratedDeriv_const_add (Nat.zero_lt_succ _), jet_ex]
  rw [he] at eq
  have hid (i : ℕ) : iteratedDeriv i id (0 : ℂ) = if i = 1 then 1 else 0 :=
    iteratedDeriv_fun_id_zero
  simp [hid, mul_ite, ite_mul, Finset.sum_ite_eq', Nat.choose_one_right] at eq
  exact (eq_div_iff (by exact_mod_cast Nat.succ_ne_zero j)).mpr (by simpa [mul_comm] using eq)

/-- The shifted kernel in a form holomorphic on the whole plane.
Inputs are P(1), I, p(x), J(x), x in manuscript order. -/
def kernel (P I p J x : ℂ) : ℂ → ℂ :=
  fun a => (-P * x - p - J) + ((P + I) * ex (-x) a + (J - I) * ex (-1) a +
    (-P) * exSlope (-x) a + (P - p) * exSlope (-1) a)

theorem kernel_off_zero (P I p J x : ℂ) {a : ℂ} (ha : a ≠ 0) :
    kernel P I p J x a =
      P * (ex (-x) a - x - (ex (-x) a - ex (-1) a) / a) +
      I * (ex (-x) a - ex (-1) a) +
      p * ((1 - ex (-1) a) / a - 1) - (1 - ex (-1) a) * J := by
  simp only [kernel, exSlope_of_ne ha]
  ring

theorem kernel_jet (P I p J x : ℂ) (j : ℕ) (hj : 0 < j) :
    iteratedDeriv j (kernel P I p J x) 0 =
      (P + I) * (-x)^j + (J - I) * (-1)^j +
      (-P) * ((-x)^(j+1) / (j+1 : ℕ)) + (P-p) * ((-1)^(j+1) / (j+1 : ℕ)) := by
  have hex (c : ℂ) : ContDiffAt ℂ j (ex c) 0 := (ex_diff c).contDiff.contDiffAt
  have hq (c : ℂ) : ContDiffAt ℂ j (exSlope c) 0 := (slope_diff c).contDiff.contDiffAt
  unfold kernel
  rw [iteratedDeriv_const_add hj]
  repeat rw [iteratedDeriv_fun_add (by fun_prop (disch := first | apply hex | apply hq | assumption)) (by fun_prop (disch := first | apply hex | apply hq | assumption))]
  simp only [iteratedDeriv_const_mul_field, jet_ex, jet_exSlope]

theorem kernel_jet_two (P I p J x : ℂ) :
    iteratedDeriv 2 (kernel P I p J x) 0 =
      -P * (1/3-x^2-x^3/3) - (1-x^2)*I + p/3 + J := by
  rw [kernel_jet _ _ _ _ _ _ (by decide)]
  norm_num
  ring

theorem kernel_jet_three (P I p J x : ℂ) :
    iteratedDeriv 3 (kernel P I p J x) 0 =
      P * (1/4-x^3-x^4/4) + (1-x^3)*I - p/4 - J := by
  rw [kernel_jet _ _ _ _ _ _ (by decide)]
  norm_num
  ring

end ZeroMultiplicity.Reflected
