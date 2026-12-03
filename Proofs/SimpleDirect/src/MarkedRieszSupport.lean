/-
Michael Devine <mike@circumjovial.com> | https://circumjovial.com
Finite integer-exponent bounds for the raw forty-box marked terms.
-/
import M40Enlargement
import MarkedShapeProof
namespace FortyBoxMarkedRiesz
open FortyBoxGram

def families : List (List ℕ) := ((M40Witness.allDetectors.toList.map
    (fun r => r.1.toList)).eraseDups).filter (fun l => !l.isEmpty)

def degreeCheck : Bool := M40Witness.allDetectors.toList.all fun r =>
  r.1.isEmpty || decide (r.2+markWeight r.1.toList+3 ≤ 22)

theorem degreeCheck_true : degreeCheck = true := by decide +kernel

theorem shape_of_mem (ls : List ℕ) (_hs : ls ∈ families) (t : Term) (ht : t ∈ terms [] ls) :
    t.s ≤ 1 ∧ t.v < 0 ∧ -3-(markWeight ls:ℤ) ≤ t.s+t.u+t.v :=
  all_unmarked_shapes ls t ht

theorem shifts_bounded (h k c s : ℕ) (hcap : h+k+c ≤ 23) (hs : s ∈ poles h k c) :
    s ≤ 22 := by
  rw [poles,List.mem_append] at hs
  rcases hs with h₁ | h₂
  · have := List.mem_range.mp h₁
    omega
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h₂
    have := List.mem_range.mp hi
    omega

/-- All contributing coefficients of a marked Gram cross-row are represented
by monomials of degree at most 22 in the unmarked slope. -/
theorem marked_term_degree (ls : List ℕ) (hs : ls ∈ families) (t : Term)
    (ht : t ∈ terms [] ls) {j : ℕ} (hdeg : j+markWeight ls+3 ≤ 22)
    (hj : t.u ≤ (j:ℤ)) :
    let h := (1-t.s).toNat
    let k := ((j:ℤ)-t.u).toNat
    let c := (-t.v).toNat
    (poles h k c ≠ []) ∧ ∀ s ∈ poles h k c, s ≤ 22 := by
  obtain ⟨ha,hc,hsum⟩ := shape_of_mem ls hs t ht
  dsimp only
  have H : 0 ≤ 1-t.s := by omega
  have K : 0 ≤ (j:ℤ)-t.u := by omega
  have C : 0 < -t.v := by omega
  constructor
  · intro he
    have he' := congrArg List.length he
    simp [poles] at he'
    omega
  · intro s hm
    exact shifts_bounded _ _ _ _ (by omega) hm

end FortyBoxMarkedRiesz
