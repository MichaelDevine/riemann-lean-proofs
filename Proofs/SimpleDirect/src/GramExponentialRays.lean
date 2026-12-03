/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   The eight frequency rays on the finite-height Dirichlet exponential terms. -/
import GramCubicRayLimit

noncomputable section
open Complex Filter Topology BHB.MTP
open scoped BigOperators
namespace FortyBoxGram.CubicRays

def exponential (A N B W a n b w : ℂ) := exp (A*a+N*n+B*b+W*w)

private theorem exponential_cc {r : ℝ} (hr : 0<r) (k : ℕ) (a b : ℂ) :
    cc r k (fun z => exp (a+b*z)) = exp a * (b^k / (k.factorial:ℂ)) := by
  simp only [Complex.exp_add]
  rw [cc_const_mul,cc_exp hr]

private theorem outer_exp {r : ℝ} (hr : 0<r) (k : ℕ) (a c : ℂ) :
    cc r k (fun z => exp (a*z)*c) = (a^k/(k.factorial:ℂ))*c := by
  simp_rw [mul_comm (exp _) c]
  rw [cc_const_mul,cc_exp hr]; ring

theorem exponential_dd {r : ℝ} (hr : 0<r) (A N B W : ℂ) :
    -DDc r (exponential A N B W) = A*B*(A+N+W) := by
  have inner (a n w : ℂ) : cc r 1 (fun b => exponential A N B W a n b w) =
      exp (A*a+N*n+W*w)*B := by
    have eq : (fun b => exponential A N B W a n b w) = (fun b => exp ((A*a+N*n+W*w)+B*b)) := by
      ext b; unfold exponential; congr 1; ring
    rw [eq,exponential_cc hr]; simp
  unfold DDc
  simp_rw [inner]
  simp only [mul_zero,add_zero,zero_add]
  have nterm (a c : ℂ) : cc r 1 (fun z => exp (A*a+c*z)*B) = exp (A*a)*(c*B) := by
    have eq : (fun z => exp (A*a+c*z)*B) = (fun z => B*exp (A*a+c*z)) := funext fun _ => mul_comm _ _
    rw [eq,cc_const_mul,exponential_cc hr]; simp; ring
  simp_rw [nterm,outer_exp hr]
  norm_num
  ring

theorem exponential_rule {r τ : ℝ} (hr : 0<r) (hτ : 0<τ) (A N B W : ℂ) :
    -DDc r (exponential A N B W) = diff (ray τ (exponential A N B W)) := by
  rw [exponential_dd hr]
  have along (a b c : ℂ) :
      ray τ (exponential A N B W) a b c = (A*a+(A+N+W)*b+B*c)^3/6 := by
    unfold ray exponential
    have eq : (fun z : ℂ => exp (A*((a+b)*z)+N*(b*z)+B*(c*z)+W*(b*z))) =
        (fun z => exp ((A*a+(A+N+W)*b+B*c)*z)) := by
      ext z; congr 1; ring
    rw [eq,cc_exp hτ]
    norm_num
    <;> ring
  unfold diff
  simp_rw [along]
  ring

#print axioms exponential_rule
end FortyBoxGram.CubicRays
end
