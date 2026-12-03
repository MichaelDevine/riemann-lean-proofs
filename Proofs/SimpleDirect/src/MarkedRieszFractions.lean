/-
Michael Devine <mike@circumjovial.com> | https://circumjovial.com
Polynomial Riesz representatives for collected unmarked/marked Mellin terms.
-/
import Mathlib

namespace FortyBoxMarkedRiesz

/-- A coefficient of v^s in the Riesz polynomial generates 1/(m+s)
against slope v^(m-1), after factoring out the taper derivative m. -/
abbrev Coefficients := List (ℕ × ℚ)
def response (m : ℚ) : Coefficients → ℚ
  | [] => 0
  | (s,a)::l => a/(m+s) + response m l

/-- Multiply a sum of simple fractions by one new simple denominator. -/
def insertShift (t : ℕ) : Coefficients → Coefficients
  | [] => []
  | (s,a)::l => (s, a/((t:ℚ)-s)) :: (t, -a/((t:ℚ)-s)) :: insertShift t l

theorem response_insert (m : ℚ) (hm : 0 < m) (t : ℕ) (l : Coefficients)
    (ht : ∀ a ∈ l, a.1 ≠ t) :
    response m (insertShift t l) = response m l / (m+t) := by
  induction l with
  | nil => simp [insertShift,response]
  | cons p l ih =>
    obtain ⟨s,a⟩ := p
    have hst : s ≠ t := ht _ (List.mem_cons_self ..)
    have hst' : (t:ℚ)-s ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hst.symm)
    have hd : m+(t:ℚ) ≠ 0 := by positivity
    have hd' : m+(s:ℚ) ≠ 0 := by positivity
    have htl : ∀ x ∈ l, x.1 ≠ t := fun x hx => ht x (by simp [hx])
    simp only [insertShift,response,ih htl]
    field_simp [hd, hd', hst'] <;> ring

theorem insert_support (t : ℕ) (l : Coefficients) :
    ∀ a ∈ insertShift t l, a.1=t ∨ ∃ b ∈ l, b.1=a.1 := by
  induction l with
  | nil => simp [insertShift]
  | cons b l ih =>
    obtain ⟨s,c⟩ := b
    intro a ha
    simp only [insertShift,List.mem_cons] at ha
    rcases ha with rfl | rfl | h
    · exact Or.inr ⟨_,List.mem_cons_self ..,rfl⟩
    · exact Or.inl rfl
    · rcases ih _ h with ht | ⟨b,hb,he⟩
      · exact Or.inl ht
      · exact Or.inr ⟨b,List.mem_cons_of_mem _ hb,he⟩

/-- Nonempty distinct integer shifts are precisely what prevents an endpoint
derivative and repeated poles. This theorem constructs a finite polynomial
representative at all taper degrees at once. -/
theorem representation (shifts : List ℕ) (hn : shifts ≠ []) (hd : shifts.Nodup) :
    ∃ l : Coefficients, (∀ a ∈ l, a.1 ∈ shifts) ∧
      ∀ m : ℚ, 0 < m → response m l = 1 / (shifts.map (fun (s : ℕ) => m+(s:ℚ))).prod := by
  induction shifts with
  | nil => exact (hn rfl).elim
  | cons t tail ih =>
    by_cases he : tail = []
    · subst tail
      exact ⟨[(t,1)], by simp, by simp [response]⟩
    · obtain ⟨l,hl,hrep⟩ := ih he (List.nodup_cons.mp hd).2
      refine ⟨insertShift t l, ?_, ?_⟩
      · intro a ha
        rcases insert_support t l a ha with e | ⟨b,hb,e⟩
        · simp [e]
        · exact List.mem_cons_of_mem t (e ▸ hl b hb)
      · intro m hm
        have hnot : ∀ a ∈ l, a.1 ≠ t := by
          intro a ha het
          exact (List.nodup_cons.mp hd).1 (het ▸ hl a ha)
        rw [response_insert m hm t l hnot,hrep m hm]
        simp only [List.map_cons,List.prod_cons,div_div]
        rw [mul_comm]

end FortyBoxMarkedRiesz
