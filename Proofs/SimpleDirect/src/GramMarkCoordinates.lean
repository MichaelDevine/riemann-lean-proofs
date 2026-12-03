/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramActualShapeLimit

open scoped BigOperators Nat Real
open Distinct67
open Classical
noncomputable section
namespace FortyBoxGram.Pattern

abbrev Dim {L R : Type*} [Fintype L] [Fintype R] (t : Match L R) := Fintype.card (Joint t)

def number {L R : Type*} [Fintype L] [Fintype R] (t : Match L R) : Joint t ≃ Fin (Dim t) :=
  Fintype.equivFin (Joint t)

def leftSlot {L R : Type*} [Fintype L] [Fintype R] (t : Match L R) : L ↪ Fin (Dim t) :=
  ⟨fun i => number t (Sum.inl i),(number t).injective.comp Sum.inl_injective⟩

def rightSlot {L R : Type*} [Fintype L] [Fintype R] (t : Match L R) : R ↪ Fin (Dim t) :=
  ⟨fun j => number t (addr t j),(number t).injective.comp (addr_injective t)⟩

def leftSet {L R : Type*} [Fintype L] [Fintype R] (t : Match L R) := Finset.univ.map (leftSlot t)
def rightSet {L R : Type*} [Fintype L] [Fintype R] (t : Match L R) := Finset.univ.map (rightSlot t)

theorem slots_cover {L R : Type*} [Fintype L] [Fintype R] (t : Match L R) :
    leftSet t ∪ rightSet t = Finset.univ := by
  ext i
  simp only [Finset.mem_union,Finset.mem_univ,iff_true]
  obtain ⟨v,hv⟩ := (number t).surjective i
  rcases v with j|q
  · exact Or.inl (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,hv⟩)
  · refine Or.inr (Finset.mem_map.mpr ⟨q.1,Finset.mem_univ _,?_⟩)
    change number t (addr t q.1) = i
    rwa [addr_none t q.2]

def slotDegree {I J : Type*} [Fintype I] [DecidableEq J] (u : I → J) (n : I → ℕ) (k : J) :=
  ∑ i, if u i=k then n i else 0

theorem sum_slot_powers {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (u : I → J) (n : I → ℕ) (x : J → ℝ) :
    (∏ i, (x (u i))^(n i)) = ∏ k, (x k)^(slotDegree u n k) := by
  simp only [slotDegree,←Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  symm
  rw [Finset.prod_eq_single (u i)]
  · simp
  · intro j _ h; rw [if_neg h.symm,pow_zero]
  · simp

def physicalDegree {L R : Type*} [Fintype L] [Fintype R] (t : Match L R)
    (b : L → ℕ) (c : R → ℕ) (k : Fin (Dim t)) :=
  slotDegree (leftSlot t) b k + slotDegree (rightSlot t) c k

theorem physicalDegree_pos {L R : Type*} [Fintype L] [Fintype R] (t : Match L R)
    (b : L → ℕ) (c : R → ℕ) (hb : ∀ i, 2 ≤ b i) (hc : ∀ j, 2 ≤ c j) (k : Fin (Dim t)) :
    2 ≤ physicalDegree t b c k := by
  have u : k ∈ leftSet t ∪ rightSet t := (slots_cover t).symm ▸ Finset.mem_univ k
  rcases Finset.mem_union.mp u with hl|hr
  · obtain ⟨i,_,he⟩ := Finset.mem_map.mp hl
    have h := Finset.single_le_sum (s:=Finset.univ) (f:=fun i => if leftSlot t i=k then b i else 0)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [if_pos he] at h
    exact (hb i).trans (h.trans (Nat.le_add_right _ _))
  · obtain ⟨j,_,he⟩ := Finset.mem_map.mp hr
    have h := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => if rightSlot t j=k then c j else 0)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ j)
    rw [if_pos he] at h
    exact (hc j).trans (h.trans (Nat.le_add_left _ _))

theorem physical_weights {L R : Type*} [Fintype L] [Fintype R] (t : Match L R)
    (b : L → ℕ) (c : R → ℕ) (hb : ∀ i, 2 ≤ b i) (hc : ∀ j, 2 ≤ c j) (x : Fin (Dim t) → ℝ) :
    (∏ i, (x (leftSlot t i))^(b i))*(∏ j, (x (rightSlot t j))^(c j)) =
    ∏ k, (x k)^((physicalDegree t b c k-2)+2) := by
  rw [sum_slot_powers (leftSlot t) b x,sum_slot_powers (rightSlot t) c x,←Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [←pow_add,Nat.sub_add_cancel (physicalDegree_pos t b c hb hc k)]
  rfl

end FortyBoxGram.Pattern
end
