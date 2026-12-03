/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import Frontier318Repair
import Frontier318IntegerInputs
open scoped BigOperators
namespace Frontier318Finite
open FortyBoxCholesky FortyBoxRitzInt

def scaledTrial (a : ZMat) : ZMat := fun i j=>
  nearest ((2^192)*a i j) Frontier318.denom-(if i=j then 2^142 else 0)

def pivotCheck (a : ZMat) : Bool :=
  let l:=prefixes (scaledTrial a) 318
  (List.finRange 318).all fun j=>
    let t:=readCell l j j.val
    decide (1<t ∧ t<(2:ℤ)^100)

theorem pivotCheck_spec (a : ZMat) (ok : pivotCheck a=true) (j : Fin 318) :
    1 < lower (scaledTrial a) j j ∧ lower (scaledTrial a) j j<(2:ℤ)^100 := by
  unfold pivotCheck at ok
  dsimp only at ok
  have h := List.all_eq_true.mp ok j (List.mem_finRange j)
  simpa [lower] using h

noncomputable def realScaled (a:ZMat) : RMat := fun i j => (2^192:ℝ)*(a i j:ℝ)/(Frontier318.denom:ℝ)

theorem scaledRound (a : ZMat) (i j : I) :
    |realScaled a i j-((scaledTrial a i j:ℤ)+(if i=j then (2:ℝ)^142 else 0))|≤1 := by
  have pd : 0<Frontier318.denom := by decide +kernel
  have er:=FortyBoxRitzSound.nearest_error ((2^192)*a i j) Frontier318.denom pd
  have pos : 0 < (Frontier318.denom:ℝ) := by exact_mod_cast pd
  have rr : |2*(Frontier318.denom:ℝ)*(nearest ((2^192)*a i j) Frontier318.denom:ℝ)-2*(2^192*(a i j:ℝ))|≤
      (Frontier318.denom:ℝ) := by exact_mod_cast er
  have t : |(2^192*(a i j:ℝ))/(Frontier318.denom:ℝ)-
       (nearest ((2^192)*a i j) Frontier318.denom:ℝ)|≤1 := by
    apply abs_le.mpr
    obtain ⟨hb,ht⟩ := abs_le.mp rr
    constructor
    · rw [le_sub_iff_add_le,le_div_iff₀ pos]; nlinarith
    · rw [sub_le_iff_le_add,div_le_iff₀ pos]; nlinarith
  have id : ((scaledTrial a i j:ℤ):ℝ)+(if i=j then (2:ℝ)^142 else 0)=
      (nearest ((2^192)*a i j) Frontier318.denom:ℝ) := by
    by_cases e:i=j
    · simp only [scaledTrial,if_pos e,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,sub_add_cancel]
    · simp [scaledTrial,e]
  rw [id]
  exact t

theorem positive_of_check (a : ZMat) (sym : (realScaled a).IsHermitian)
    (test : pivotCheck a=true) : (realScaled a).PosDef :=
  positive_of_trial _ _ sym (scaledRound a) (pivotCheck_spec a test)
end Frontier318Finite
