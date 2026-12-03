/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import Mathlib
open scoped BigOperators
namespace Frontier318Finite
open Matrix
variable {i j R : Type*} [Fintype i] [Fintype j] [CommRing R]

def frob (a b : Matrix i j R) : R := ∑ x,∑ y,a x y*b x y

theorem frob_trace (a b : Matrix i j R) : frob a b=(a*b.transpose).trace := by
  simp [frob,Matrix.trace,Matrix.mul_apply,Matrix.diag,Matrix.transpose_apply]

/-- All finite detector costs can be priced by two bounded-dimension rectangular
integer products. The identity is exact for any rational trial V. -/
theorem trace_cost (m n o : Matrix i i R) (g : Matrix j j R) (v c : Matrix j i R)
    (ms : m.transpose=m) (os : o.transpose=o) (gs : g.transpose=g) :
    1-(n*o).trace+(m*(c.transpose*v+v.transpose*c-v.transpose*g*v)).trace=
      1-frob n o+2*frob (v*m) c-frob (v*m*v.transpose) g := by
  have h1 : (m*(c.transpose*v)).trace=(v*m*c.transpose).trace := by
    rw [←Matrix.mul_assoc,Matrix.trace_mul_cycle]
  have h2 : (m*(v.transpose*c)).trace=(v*m*c.transpose).trace := by
    rw [←Matrix.mul_assoc,Matrix.trace_mul_cycle]
    rw [←Matrix.trace_transpose (c*m*v.transpose)]
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,ms,Matrix.mul_assoc]
  have h3 : (m*(v.transpose*g*v)).trace=(v*m*v.transpose*g).trace := by
    rw [←Matrix.mul_assoc,Matrix.trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_sub,Matrix.mul_add,Matrix.trace_sub,Matrix.trace_add,h1,h2,h3]
  simp only [frob_trace,os,gs]
  ring

end Frontier318Finite
