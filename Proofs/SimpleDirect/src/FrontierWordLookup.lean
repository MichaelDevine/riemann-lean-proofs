/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Canonical indexing of word pairs with a verified cache hint. -/
import FrontierTerms
open FrontierWords
namespace Frontier318
abbrev N := Fin 318
def sorted (w : RawWord) := w.mergeSort (fun a b=>decide (a ≤ b))
def code (w : RawWord) := w.foldl (fun k c=>21*k+c+1) 0
def guesses : Array N := (List.finRange 318).foldl
  (fun a i=>a.setIfInBounds (code (indexedWord i)) i) (Array.replicate 9261 0)
def index (w : RawWord) : N :=
  let s:=sorted w
  let i:=guesses[code s]?.getD 0
  if indexedWord i=s then i else ⟨min (words.idxOf s) 317,by omega⟩

theorem complete_tuples {v : RawWord} {lo : ℕ} (hs : v.Pairwise (· ≤ ·))
    (hb : ∀ i∈v,lo ≤ i ∧ i < 20) : v∈tuples v.length lo := by
  induction v generalizing lo with
  | nil => simp [tuples]
  | cons a v ih =>
    obtain ⟨ha,ha'⟩:=hb a (by simp)
    obtain ⟨hs',hs⟩:=List.pairwise_cons.mp hs
    apply List.mem_flatMap.mpr
    refine ⟨a,List.mem_map.mpr ⟨a-lo,List.mem_range.mpr (by omega),by omega⟩,?_⟩
    apply List.mem_map.mpr
    exact ⟨v,ih hs (fun i h=>⟨hs' _ h,(hb _ (by simp [h])).2⟩),rfl⟩

theorem listed_sorted {w : RawWord} (hd : w.length ≤ 3) (hc : cost w ≤ 10) :
    sorted w ∈ words := by
  let perm:=(List.mergeSort_perm w (fun a b=>decide (a ≤ b)))
  have pw:(sorted w).Perm w:=perm
  have hp : (sorted w).Pairwise (· ≤ ·) := by
    simpa only [sorted,decide_eq_true_eq] using
      (List.pairwise_mergeSort (le:=fun (a b:ℕ)=>decide (a ≤ b))
        (by intro a b c; simp only [decide_eq_true_eq]; omega)
        (by intro a b; simp only [Bool.or_eq_true,decide_eq_true_eq]; omega) w)
  have hcost : cost (sorted w)=cost w := (pw.map weight).sum_eq
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨(sorted w).length,List.mem_range.mpr (by rw [pw.length_eq]; omega),
    complete_tuples hp (fun i hi=>⟨Nat.zero_le _,?_⟩)⟩,by simpa only [decide_eq_true_eq,hcost]⟩
  have hsum : weight i ≤ (List.map weight (sorted w)).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨i,hi,rfl⟩)
  change weight i ≤ cost (sorted w) at hsum
  rw [hcost] at hsum
  unfold weight at hsum
  omega

theorem index_correct {w : RawWord} (hd : w.length ≤ 3) (hc : cost w ≤ 10) :
    indexedWord (index w)=sorted w := by
  have hm:=listed_sorted hd hc
  have h:=List.idxOf_lt_length_iff.mpr hm
  unfold index
  dsimp only
  split
  · assumption
  · have hn : words.idxOf (sorted w) ≤ 317 := by rw [length_words] at h; omega
    simpa only [indexedWord,List.get_eq_getElem,min_eq_left hn] using List.getElem_idxOf h

end Frontier318
