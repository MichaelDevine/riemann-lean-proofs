/-
Michael Devine <mike@circumjovial.com> | https://circumjovial.com
Finite grid expansion of each reflected mixed row, including the endpoints.
-/
import ClippedCoeffBridge

namespace FortyBoxSpline
open M40Ordinary M40Mixed
open scoped BigOperators

def grid : Finset (ℕ × ℕ) := (Finset.range 21) ×ˢ (Finset.range 6)

def Expands (P : KnotFunctional → ℚ) : Prop :=
  ∀ F, P F = ∑ d ∈ grid, F d.1 d.2 * P (pick d)

private theorem read_expands (k p : ℕ) (hk : k≤20) (hp : p≤5) :
    Expands (fun F => F k p) := by
  intro F
  have hd : (k,p) ∈ grid := by simp [grid]; omega
  rw [Finset.sum_eq_single (k,p)]
  · simp [pick]
  · intro d _ hd'
    have hh : ¬(k = d.1 ∧ p = d.2) := by
      rintro ⟨h₁,h₂⟩
      exact hd' (Prod.ext h₁.symm h₂.symm)
    simp [pick,hh]
  · exact fun h => (h hd).elim

private theorem scalar_expands (c : ℚ) {P : KnotFunctional → ℚ} (hP : Expands P) :
    Expands (fun F => c*P F) := by
  intro F
  dsimp only
  rw [hP F,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring

private theorem add_expands {P Q : KnotFunctional → ℚ} (hP : Expands P) (hQ : Expands Q) :
    Expands (fun F => P F+Q F) := by
  intro F
  dsimp only
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib,hP F,hQ F]

private theorem sub_expands {P Q : KnotFunctional → ℚ} (hP : Expands P) (hQ : Expands Q) :
    Expands (fun F => P F-Q F) := by
  intro F
  dsimp only
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,hP F,hQ F]

private theorem list_expands {α : Type*} (xs : List α) (f : α → KnotFunctional → ℚ)
    (h : ∀ x ∈ xs, Expands (f x)) :
    Expands (fun F => (xs.map (fun x => f x F)).sum) := by
  induction xs with
  | nil => intro F; simp
  | cons x xs ih =>
    simpa only [List.map_cons,List.sum_cons] using add_expands
      (h x (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem corner_expands (q n i j cut : ℕ) (hc : cut≤20) (hp : i+j+n+q≤5) :
    Expands (fun F => applyCorner F q n i j cut) :=
  scalar_expands _ (read_expands cut _ hc hp)

private theorem one_expands (c h q : ℕ) (hq : q≤1) :
    Expands (fun F => oneR (applyCorner F q) c 0 h) := by
  unfold oneR
  apply list_expands
  intro i hi
  have hi' := List.mem_range.mp hi
  apply scalar_expands
  exact corner_expands _ _ _ _ _ (Nat.sub_le ..) (by omega)

private theorem two_expands (a b h l q : ℕ) (hq : q≤1) :
    Expands (fun F => twoR (applyCorner F q) a 0 b 0 h l) := by
  unfold twoR
  apply list_expands
  intro i hi
  have hi' := List.mem_range.mp hi
  apply list_expands
  intro j hj
  have hj' := List.mem_range.mp hj
  apply scalar_expands
  exact corner_expands _ _ _ _ _ (Nat.sub_le ..) (by omega)

private theorem cut_expands (ls : List ℕ) (q : ℕ) (hq : q≤1) :
    Expands (fun F => cutResponse F (ls.map (fun c => (c,0))) q) := by
  rcases ls with _ | ⟨a,ls⟩
  · exact read_expands 20 q (by decide) (by omega)
  rcases ls with _ | ⟨b,ls⟩
  · exact sub_expands (one_expands _ _ _ hq) (one_expands _ _ _ hq)
  rcases ls with _ | ⟨c,ls⟩
  · exact add_expands (sub_expands (sub_expands (two_expands _ _ _ _ _ hq)
      (two_expands _ _ _ _ _ hq)) (two_expands _ _ _ _ _ hq)) (two_expands _ _ _ _ _ hq)
  · intro F; simp [cutResponse]

private theorem part_expands (l r : List ℕ) : Expands (fun F => partResponse F l r) := by
  unfold partResponse
  exact add_expands (scalar_expands _ (cut_expands l 0 (by decide)))
    (scalar_expands _ (cut_expands l 1 (by decide)))

theorem word_expands (w : Word) : Expands (fun F => wordResponse F w) := by
  cases w with
  | empty => exact part_expands [] []
  | one a => exact sub_expands (part_expands [] [a]) (part_expands [a] [])
  | two a b => exact add_expands (sub_expands (sub_expands (part_expands [] [a,b])
      (part_expands [a] [b])) (part_expands [b] [a])) (part_expands [a,b] [])

theorem word_expands_at (w : Word) (F : KnotFunctional) :
    wordResponse F w = ∑ d ∈ grid, F d.1 d.2 * wordResponse (pick d) w :=
  word_expands w F

def innerGrid (k p : ℕ) : Prop := 0<k ∧ k<20 ∧ 0<p ∧ p≤5
instance (k p : ℕ) : Decidable (innerGrid k p) := by unfold innerGrid; infer_instance

/-- All endpoint terms are kept in the full grid identity. A residual
annihilating these coordinates leaves exactly the sparse interior rows. -/
theorem word_inner_expansion (w : Word) (F : KnotFunctional)
    (hz : ∀ k p, ¬innerGrid k p → F k p = 0) :
    wordResponse F w = ∑ d ∈ grid, F d.1 d.2 * M40Clipped.coeff w d := by
  rw [word_expands_at w F]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : innerGrid d.1 d.2
  · obtain ⟨ha,hb,_,_⟩ := hd
    rw [coeff_pick d ha hb]
  · rw [hz _ _ hd,zero_mul,zero_mul]

end FortyBoxSpline
