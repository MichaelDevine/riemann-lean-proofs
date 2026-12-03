/-
Michael Devine <mike@circumjovial.com> | https://circumjovial.com
Each native clipped matrix entry as the mixed moment and Gram of trial slopes.
-/
import ClippedHighApprox

noncomputable section
open FortyBoxClipped
namespace FortyBoxSpline
open M40Ordinary M40Clipped

private theorem directionBounds :
    directions.all (fun d => decide (d.1≤20 ∧ 0<d.2 ∧ d.2≤5)) = true := by decide +kernel

private theorem bounds (d : Direction) (hd : d∈directions) :
    d.1≤20 ∧ 0<d.2 ∧ d.2≤5 := of_decide_eq_true (List.all_eq_true.mp directionBounds d hd)

def residualSlope (d : Direction) : Slope :=
  restrictUnit (remnant d.1 (d.2-1)) (cont_remnant d.1 (d.2-1))

def scaledSlope (w : Word) : Slope :=
  (6*(psi:ℝ)) • (directions.map (fun d => (coeff w d : ℝ) • residualSlope d)).sum

private theorem sum_match {α : Type*} {R : Type*} [AddCommMonoid R]
    (l : List α) (f g : α → R) (h : ∀ x∈l, f x = g x) :
    (l.map f).sum=(l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [h x (List.mem_cons_self ..),ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem cast_total {α : Type*} (l : List α) (f : α → ℚ) :
    (((l.map f).sum : ℚ) : ℝ) = (l.map (fun x => (f x : ℝ))).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]

theorem apply_scaled (L : Slope →L[ℝ] ℝ) (w : Word) :
    L (scaledSlope w) = (6*(psi:ℝ)) * (directions.map
      (fun d => (coeff w d : ℝ) * L (residualSlope d))).sum := by
  simp [scaledSlope,map_list_sum,List.map_map,Function.comp_def,smul_eq_mul]

theorem against_comm (f g : Slope) : against f g = against g f := by
  change integralUnit (f*g) = integralUnit (g*f)
  rw [mul_comm]

theorem direction_pair (d e : Direction) (hd : d∈directions) (he : e∈directions) :
    against (residualSlope d) (residualSlope e) = (complement d e : ℝ) := by
  have bd := bounds d hd
  have be := bounds e he
  have hdp : d.2-1+1=d.2 := by omega
  have hep : e.2-1+1=e.2 := by omega
  rw [against_comm,residualSlope,residualSlope,against_restrict,complement_spec _ _ _ _ bd.1 be.1
    (by omega) (by omega),hdp,hep]

theorem direction_word (w : Word) (d : Direction) (hd : d∈directions) :
    wordFunctional w (residualSlope d) = (wordResponse (tabInput d) w : ℝ) := by
  have bd := bounds d hd
  have hdp : d.2-1+1=d.2 := by omega
  rw [residualSlope,functional_residual _ _ _ bd.1 (by omega),hdp]

theorem scaled_mixed (u v : Word) :
    wordFunctional v (scaledSlope u) = (clippedEntry u v : ℝ) := by
  rw [apply_scaled,clipped_entry_response, Rat.cast_mul,cast_total]
  push_cast
  congr 1
  apply sum_match
  intro d hd
  rw [direction_word _ _ hd]

private theorem scaled_low (u : Word) (j : ℕ) (hj : j<23) :
    against (legSlope j) (scaledSlope u) = 0 := by
  rw [apply_scaled]
  suffices he : (directions.map (fun d => (coeff u d : ℝ)*
      against (legSlope j) (residualSlope d))).sum=0 by rw [he,mul_zero]
  have hz := sum_match directions (fun d => (coeff u d : ℝ) *
      against (legSlope j) (residualSlope d)) (fun _ => 0) (by
    intro d hd
    have fixed := remnant_fixed d.1 (d.2-1) (bounds d hd).1
    have H := eraseLow_orthogonal (residualSlope d) j hj
    change eraseLow (residualSlope d)=residualSlope d at fixed
    rw [fixed] at H
    rw [H,mul_zero])
  simpa using hz

theorem scaled_fixed (u : Word) : eraseLow (scaledSlope u) = scaledSlope u :=
  eraseLow_fixed _ (scaled_low u)

private theorem direction_scaled (v : Word) (d : Direction) (hd : d∈directions) :
    against (residualSlope d) (scaledSlope v) =
      (6*(psi:ℝ)) * wordFunctional v (residualSlope d) := by
  rw [apply_scaled,direction_word _ _ hd,residual_word,cast_total]
  congr 1
  apply sum_match
  intro e he
  rw [direction_pair _ _ hd he]
  push_cast <;> ring

theorem scaled_gram (u v : Word) :
    against (scaledSlope u) (scaledSlope v) = (6*(psi:ℝ))*(clippedEntry u v : ℝ) := by
  rw [against_comm,apply_scaled,← scaled_mixed,apply_scaled]
  have hf : (directions.map (fun d => (coeff u d : ℝ) *
      against (scaledSlope v) (residualSlope d))).sum =
      (directions.map (fun d => (6*(psi:ℝ))*((coeff u d : ℝ) *
        wordFunctional v (residualSlope d)))).sum := by
    apply sum_match
    intro d hd
    rw [against_comm,direction_scaled _ _ hd]
    ring
  rw [hf]
  have factor (l : List Direction) : (l.map (fun d => (6*(psi:ℝ))*
      ((coeff u d : ℝ)*wordFunctional v (residualSlope d)))).sum =
      (6*(psi:ℝ))*(l.map (fun d => (coeff u d : ℝ)*wordFunctional v (residualSlope d))).sum := by
    induction l with
    | nil => simp
    | cons d l ih => simp [ih,mul_add]
  rw [factor]

end FortyBoxSpline
end
