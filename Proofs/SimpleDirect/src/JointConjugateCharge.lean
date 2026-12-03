/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import JointSpectralCharge
namespace FortyBoxJointSpectral
open BigOperators Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pull the unknown simple stratum through an arbitrary verified invertible
congruence. Only the spectrum of the known signed full core remains. -/
theorem congruence (k m l r : Matrix ι ι ℝ) (hr : r*l=1) (hl : l*r=1)
    (hp : (l*star l+m).PosSemidef) (hn : (l*star l-m).PosSemidef)
    (hcore : (star l*k*l).IsHermitian) :
    -(∑ i,|hcore.eigenvalues i|) ≤ (k*m).trace := by
  let b := r*m*star r
  have rl : r*(l*star l)*star r=(1:Matrix ι ι ℝ) := by
    calc
      _ = (r*l)*star (r*l) := by simp [mul_assoc]
      _ = _ := by rw [hr]; simp
  have sp := hp.mul_mul_conjTranspose_same r
  have sn := hn.mul_mul_conjTranspose_same r
  rw [←Matrix.star_eq_conjTranspose] at sp sn
  simp only [mul_add,add_mul,mul_sub,sub_mul,rl] at sp sn
  have h := lower (star l*k*l) b hcore sp sn
  have shr : star r*star l=(1:Matrix ι ι ℝ) := by
    rw [←star_mul,hl,star_one]
  have tr : ((star l*k*l)*b).trace=(k*m).trace := by
    have eq : (star l*k*l)*b=(star l*k*m)*star r := by
      unfold b
      calc
        _ = ((star l*k)*(l*r)*m)*star r := by simp only [mul_assoc]
        _ = _ := by rw [hl,mul_one]
    rw [eq,Matrix.trace_mul_comm]
    have eq' : star r*(star l*k*m)=(star r*star l)*k*m := by simp only [mul_assoc]
    rw [eq',shr,one_mul]
  rw [tr] at h
  exact h

/-- Loewner guards produce the two required signed inequalities. -/
theorem loewner (h s o a : Matrix ι ι ℝ) (hh : (s-h).PosSemidef)
    (ho : (o-s).PosSemidef) (ha : (a-(o-h)).PosSemidef) :
    (a+(s+s-o-h)).PosSemidef ∧ (a-(s+s-o-h)).PosSemidef := by
  constructor
  · convert ha.add (hh.add hh) using 1 <;> abel
  · convert ha.add (ho.add ho) using 1 <;> abel

end FortyBoxJointSpectral
