/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramPhysicalLocalBound
import GramTupleCoordinates

open Complex BHB.MTP Distinct67
open scoped BigOperators
open Classical
noncomputable section
namespace FortyBoxGram.Physical

def pulseFunction (e α ν β w : ℂ) (k : PrimeRole) (x : ℝ) : ℂ :=
  localLimit (-(exp (-(e+w)*(x:ℂ)))) (msh e α ν β w x-1) k

theorem pulse_continuous (e α ν β w : ℂ) (k : PrimeRole) :
    Continuous (pulseFunction e α ν β w k) := by
  cases k <;> unfold pulseFunction localLimit msh <;> fun_prop

theorem physical_pulse {T : ℝ} (hT : 1 < T) {p : ℕ} (hp : p.Prime)
    (e α ν β w : ℂ) (k : PrimeRole) :
    let L := Real.log T
    limitingFactor (e/L) (α/L) (ν/L) (β/L) (w/L) k p = pulseFunction e α ν β w k (un T p) := by
  let L := Real.log T
  have hL : (L:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hT).ne'
  have p0 : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  dsimp only [limitingFactor,pulseFunction]
  apply congrArg₂ (fun a q => localLimit a q k)
  · rw [Complex.cpow_def_of_ne_zero p0,←Complex.natCast_log]
    apply congrArg Neg.neg
    apply congrArg Complex.exp
    change ((Real.log p:ℝ):ℂ)*(-(e/L+w/L)) = -(e+w)*((Real.log p/L:ℝ):ℂ)
    push_cast
    ring
  · unfold msh
    simp only [un,Complex.ofReal_div]
    have ea (a : ℂ) : (a/(L:ℂ))*((Real.log p:ℝ):ℂ) = a*(((Real.log p:ℝ):ℂ)/(L:ℂ)) := by ring
    dsimp only [L] at ea
    simp only [←add_div,←sub_div,ea]

def slotRole {I : Type*} [DecidableEq I] (D A B : Finset I) (i : I) : PrimeRole :=
  if i ∈ D then .shared else if i ∈ A then (if i ∈ B then .bothFree else .freeLeft) else .freeRight

theorem primeRole_coordinates {I : Type*} [DecidableEq I] (x : I ↪ ℕ) (D A B : Finset I) (i : I) :
    primeRole (D.map x) (A.map x) (B.map x) (x i) = slotRole D A B i := by
  simp [primeRole,slotRole]

end FortyBoxGram.Physical
end
