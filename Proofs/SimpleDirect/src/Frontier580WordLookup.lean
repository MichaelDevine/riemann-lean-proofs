/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Canonical indexing of word pairs among the 580 words of degree at most four.
   Degree-four companion of `FrontierWordLookup`. The index of a word is the position of its
   sorted form; it is correct for every word of at most four letters and cost at most ten. -/
import Frontier580WordIndex
import FrontierWordLookup
open FrontierWords
namespace Frontier580
open Frontier318 (RawWord Pair Term sorted)

abbrev N4 := Fin 580

/-- Canonical index: the position of the sorted word in `words4`. -/
def index4 (w : RawWord) : N4 := ⟨min (words4.idxOf (sorted w)) 579,by omega⟩

/-- Both sides of a pair have at most four letters and cost at most ten. -/
def permitted4 (p : Pair) : Prop :=
  p.1.length ≤ 4 ∧ cost p.1 ≤ 10 ∧ p.2.length ≤ 4 ∧ cost p.2 ≤ 10

theorem sorted_pairwise (w : RawWord) : (sorted w).Pairwise (· ≤ ·) := by
  simpa only [sorted,decide_eq_true_eq] using
    (List.pairwise_mergeSort (le:=fun (a b:ℕ)=>decide (a ≤ b))
      (by intro a b c; simp only [decide_eq_true_eq]; omega)
      (by intro a b; simp only [Bool.or_eq_true,decide_eq_true_eq]; omega) w)

theorem listed_sorted4 {w : RawWord} (hd : w.length ≤ 4) (hc : cost w ≤ 10) :
    sorted w ∈ words4 := by
  have pw:(sorted w).Perm w:=List.mergeSort_perm w (fun a b=>decide (a ≤ b))
  have hp:=sorted_pairwise w
  have hcost : cost (sorted w)=cost w := (pw.map weight).sum_eq
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨(sorted w).length,List.mem_range.mpr (by rw [pw.length_eq]; omega),
    Frontier318.complete_tuples hp (fun i hi=>⟨Nat.zero_le _,?_⟩)⟩,by simpa only [decide_eq_true_eq,hcost]⟩
  have hsum : weight i ≤ (List.map weight (sorted w)).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨i,hi,rfl⟩)
  change weight i ≤ cost (sorted w) at hsum
  rw [hcost] at hsum
  unfold weight at hsum
  omega

theorem index4_correct {w : RawWord} (hd : w.length ≤ 4) (hc : cost w ≤ 10) :
    indexedWord4 (index4 w)=sorted w := by
  have hm:=listed_sorted4 hd hc
  have h:=List.idxOf_lt_length_iff.mpr hm
  have hn : words4.idxOf (sorted w) ≤ 579 := by rw [length_words4] at h; omega
  simpa only [index4,indexedWord4,List.get_eq_getElem,min_eq_left hn] using List.getElem_idxOf h

/-- The index is determined by the sorted word. -/
theorem index4_eq_iff {w : RawWord} (hd : w.length ≤ 4) (hc : cost w ≤ 10) (i : N4) :
    index4 w=i ↔ indexedWord4 i=sorted w := by
  constructor
  · rintro rfl; exact index4_correct hd hc
  · intro h; exact indexedWord4_injective ((index4_correct hd hc).trans h.symm)

def nondecreasing : List ℕ → Bool
  | a::b::t => decide (a ≤ b) && nondecreasing (b::t)
  | _ => true

theorem nondecreasing_pairwise : ∀ l : List ℕ,nondecreasing l=true → l.Pairwise (· ≤ ·)
  | [],_ => List.Pairwise.nil
  | [a],_ => List.pairwise_singleton _ _
  | a::b::t,h => by
    simp only [nondecreasing,Bool.and_eq_true,decide_eq_true_eq] at h
    have ih:=nondecreasing_pairwise (b::t) h.2
    refine List.pairwise_cons.mpr ⟨?_,ih⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp ih).1 x hx)

set_option maxRecDepth 100000 in
theorem all_nondecreasing4 : words4.all nondecreasing=true := by rw [words4_eq]; decide +kernel

/-- Every listed word is already sorted. -/
theorem sorted_listed4 {w : RawWord} (h : w ∈ words4) : sorted w=w := by
  have hp:=nondecreasing_pairwise w (List.all_eq_true.mp all_nondecreasing4 w h)
  exact List.mergeSort_of_pairwise (hp.imp fun h=>decide_eq_true h)

theorem index4_indexed (i : N4) : index4 (indexedWord4 i)=i := by
  have hm:=indexedWord4_mem i
  have hv:=listed_valid4 hm
  simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hv
  exact (index4_eq_iff (length_le4 hm) hv.2 i).mpr (sorted_listed4 hm).symm

#print axioms index4_correct
#print axioms index4_indexed
end Frontier580
