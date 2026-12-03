/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   The full signed finite subset sum can be integrated term-by-term. -/
import FrontierUnsignedWord
import FrontierAtomLinear
noncomputable section
open MeasureTheory FortyBoxMarked
open scoped BigOperators
namespace FrontierCubature
theorem part_cont {d:ℕ} (l:Label) (j:ℕ) (s:Fin d→Bool) : Continuous (realPart l j s):=by
  have mc (s:Fin d→Bool) (p:ℕ):Continuous (markSum s · p):=continuous_finsetSum _ fun i _=>by
    by_cases h:s i=true <;> simp [h] <;> fun_prop
  have ac:Continuous (active s):=continuous_finsetSum _ fun i _=>by
    by_cases h:s i=true <;> simp [h] <;> fun_prop
  have cp (k:ℕ):Continuous (cap s k):=by unfold cap ramp;fun_prop (disch:=assumption)
  cases l <;> unfold realPart <;> fun_prop (disch:=assumption)

theorem rect_sum {α:Type*} [Fintype α] {d:ℕ} (c:Fin d→ℕ) (f:α→(Fin d→ℝ)→ℝ) (hf:∀i,Continuous (f i)) :
    rectangle d c (fun u=>∑i,f i u)=∑i,rectangle d c (f i):=by
  rw [rectangle_plain _ _ (continuous_finsetSum _ (fun i _=>hf i))]
  simp_rw [rectangle_plain _ _ (hf _),Finset.mul_sum]
  exact integral_finsetSum _ (fun i _=>cells_integrable zero_lt_one c (hf i))

theorem rect_complete {d:ℕ} (c:Fin d→ℕ) (l:Label) (n:ℕ):
    rectangle d c (complete l n)=∑S:Finset (Fin d),(-1:ℝ)^S.card*rectangle d c (realPart l (n+1) (fun i=>decide (i∈S))):=by
  unfold complete
  rw [rect_sum c (fun (S:Finset (Fin d)) t=>(-1:ℝ)^S.card*realPart l (n+1) (fun i=>decide (i∈S)) t) (fun i=>continuous_const.mul (part_cont _ _ _))]
  simp_rw [rectangle_scale]
#print axioms rect_complete
end FrontierCubature
end
