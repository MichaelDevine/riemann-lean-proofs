/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierMixedAt
import FrontierSplitPrice
namespace FrontierCDeadWords
open FrontierMixedTable FrontierCubature FrontierSplitPrice FrontierDetectors

def binSum (ws : List WP) : ℕ := (ws.map fun x => x.1 / 2).sum

theorem face_lower (w : WP) (a : ℚ × ℕ × ℚ) (ha : a ∈ face w) :
    ((w.1 / 2 : ℕ) : ℚ) / 10 ≤ a.1 := by
  obtain ⟨h, _, b⟩ := List.mem_flatMap.mp ha
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp b
  dsimp [ep]
  apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℚ) ≤ 10)
  exact_mod_cast Nat.le_add_right (w.1 / 2) h

theorem corners_lower (ws : List WP) (a : ℚ × ℕ × ℚ) (ha : a ∈ corners ws) :
    ((binSum ws : ℕ) : ℚ) / 10 ≤ a.1 := by
  induction ws generalizing a with
  | nil =>
    simp [corners, binSum] at ha ⊢
    rcases ha with ⟨rfl, _, _⟩
    norm_num
  | cons x xs ih =>
    obtain ⟨u, hu, h⟩ := List.mem_flatMap.mp ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    have h1 := face_lower x u hu
    have h2 := ih v hv
    simp only [binSum, List.map_cons, List.sum_cons, Nat.cast_add, add_div]
    exact add_le_add h1 h2

theorem trunc_dead (ws : List WP) (j : ℕ) (hj : 0 < j) (hw : 5 ≤ binSum ws) :
    FrontierMixedTable.trunc ws j = 0 := by
  unfold FrontierMixedTable.trunc
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
  have hlo : (1 / 2 : ℚ) ≤ a.1 := by
    have hc := corners_lower ws a ha
    have h5 : (1 / 2 : ℚ) ≤ ((binSum ws : ℕ) : ℚ) / 10 := by
      have : (5 : ℚ) ≤ (binSum ws : ℕ) := by exact_mod_cast hw
      linarith
    exact le_trans h5 hc
  by_cases hle : a.1 ≤ 1 / 2
  · rw [if_pos hle]
    have heq : a.1 = 1 / 2 := le_antisymm hle hlo
    rw [heq, sub_self, zero_pow (by omega : j + a.2.1 ≠ 0)]
    ring
  · rw [if_neg hle]

private theorem zipIdx_bins (ws : List WP) (i p k : ℕ) :
    ((ws.zipIdx k).map fun a => (if a.2 = i then (a.1.1, a.1.2 + p) else a.1).1 / 2) =
      ws.map (fun x => x.1 / 2) := by
  induction ws generalizing k with
  | nil => rfl
  | cons x xs ih =>
    have hf : (if k = i then (x.1, x.2 + p) else x).1 = x.1 := by split <;> rfl
    simp only [List.zipIdx_cons, List.map_cons, hf, ih (k + 1)]

theorem bumpAt_binSum (ws : List WP) (i p : ℕ) : binSum (bumpAt ws i p) = binSum ws := by
  simp only [binSum, bumpAt, List.map_map, Function.comp_def, zipIdx_bins]

theorem shared_dead (w : List ℕ) (j : ℕ) (ms : List ℕ) (hj : 0 < j)
    (hw : 5 ≤ (w.map (· / 2)).sum) :
    sharedOf FrontierMixedTable.trunc w j ms = 0 := by
  have hv : 5 ≤ binSum (w.map fun c => (c, 0)) := by
    simpa [binSum, List.map_map, Function.comp_def] using hw
  unfold sharedOf
  match ms with
  | [] => exact trunc_dead _ j hj hv
  | [a] =>
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hz
    exact trunc_dead _ j hj (by rwa [bumpAt_binSum])
  | [a, b] =>
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hz
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy
    split
    · rfl
    · exact trunc_dead _ j hj (by rwa [bumpAt_binSum, bumpAt_binSum])
  | _ :: _ :: _ :: _ => rfl

theorem rawLeft_dead (i : Fin 146) (w : List ℕ) (hw : 5 ≤ (w.map (· / 2)).sum) :
    rawLeft FrontierMixedTable.trunc (row i) w = (0, 0, 0) := by
  have hj : 0 < (row i).2 := (FrontierCertifiedMixed.row_facts i).2
  unfold rawLeft leftOf
  rcases h : (row i).1 with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · simp only [shared_dead w (row i).2 [] hj hw,
      shared_dead w ((row i).2 + 1) [] (by omega) hw, mul_zero]
  · simp only [shared_dead w (row i).2 [a] hj hw,
      shared_dead w ((row i).2 + 1) [a] (by omega) hw,
      shared_dead w (a + (row i).2 + 2) [] (by omega) hw,
      shared_dead w (a + (row i).2 + 3) [] (by omega) hw, mul_zero, add_zero]
  · simp only [shared_dead w (row i).2 [a, b] hj hw,
      shared_dead w ((row i).2 + 1) [a, b] (by omega) hw,
      shared_dead w (b + (row i).2 + 2) [a] (by omega) hw,
      shared_dead w (a + (row i).2 + 2) [b] (by omega) hw,
      shared_dead w (b + (row i).2 + 3) [a] (by omega) hw,
      shared_dead w (a + (row i).2 + 3) [b] (by omega) hw,
      shared_dead w (a + b + (row i).2 + 4) [] (by omega) hw, mul_zero, add_zero]
  · rfl

#print axioms rawLeft_dead
end FrontierCDeadWords
