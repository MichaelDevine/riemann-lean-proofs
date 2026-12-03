/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Ordered ten-bin words through degree four: the 580 words of the M10 degree-four certificate.
   The list `words4` is `FrontierWords.words` with `List.range 4` replaced by `List.range 5`. Its
   first 318 entries are the degree-three list in the same order, and entries 318 to 579 are the
   262 four-letter words. The list is also given as a literal, proved equal to the generated list
   once, so that later kernel checks never regenerate it. -/
import Frontier318WordCache
namespace FrontierWords

def words4 := ((List.range 5).flatMap (fun d=>tuples d 0)).filter (fun w=>decide (cost w≤10))

/-- The 580 words, written out. -/
def wordsLit4 : List (List ℕ) := [
  [], [0], [1], [2], [3], [4], [5], [6],
  [7], [8], [9], [10], [11], [12], [13], [14],
  [15], [16], [17], [18], [19], [0,0], [0,1], [0,2],
  [0,3], [0,4], [0,5], [0,6], [0,7], [0,8], [0,9], [0,10],
  [0,11], [0,12], [0,13], [0,14], [0,15], [0,16], [0,17], [1,1],
  [1,2], [1,3], [1,4], [1,5], [1,6], [1,7], [1,8], [1,9],
  [1,10], [1,11], [1,12], [1,13], [1,14], [1,15], [1,16], [1,17],
  [2,2], [2,3], [2,4], [2,5], [2,6], [2,7], [2,8], [2,9],
  [2,10], [2,11], [2,12], [2,13], [2,14], [2,15], [3,3], [3,4],
  [3,5], [3,6], [3,7], [3,8], [3,9], [3,10], [3,11], [3,12],
  [3,13], [3,14], [3,15], [4,4], [4,5], [4,6], [4,7], [4,8],
  [4,9], [4,10], [4,11], [4,12], [4,13], [5,5], [5,6], [5,7],
  [5,8], [5,9], [5,10], [5,11], [5,12], [5,13], [6,6], [6,7],
  [6,8], [6,9], [6,10], [6,11], [7,7], [7,8], [7,9], [7,10],
  [7,11], [8,8], [8,9], [9,9], [0,0,0], [0,0,1], [0,0,2], [0,0,3],
  [0,0,4], [0,0,5], [0,0,6], [0,0,7], [0,0,8], [0,0,9], [0,0,10], [0,0,11],
  [0,0,12], [0,0,13], [0,0,14], [0,0,15], [0,1,1], [0,1,2], [0,1,3], [0,1,4],
  [0,1,5], [0,1,6], [0,1,7], [0,1,8], [0,1,9], [0,1,10], [0,1,11], [0,1,12],
  [0,1,13], [0,1,14], [0,1,15], [0,2,2], [0,2,3], [0,2,4], [0,2,5], [0,2,6],
  [0,2,7], [0,2,8], [0,2,9], [0,2,10], [0,2,11], [0,2,12], [0,2,13], [0,3,3],
  [0,3,4], [0,3,5], [0,3,6], [0,3,7], [0,3,8], [0,3,9], [0,3,10], [0,3,11],
  [0,3,12], [0,3,13], [0,4,4], [0,4,5], [0,4,6], [0,4,7], [0,4,8], [0,4,9],
  [0,4,10], [0,4,11], [0,5,5], [0,5,6], [0,5,7], [0,5,8], [0,5,9], [0,5,10],
  [0,5,11], [0,6,6], [0,6,7], [0,6,8], [0,6,9], [0,7,7], [0,7,8], [0,7,9],
  [1,1,1], [1,1,2], [1,1,3], [1,1,4], [1,1,5], [1,1,6], [1,1,7], [1,1,8],
  [1,1,9], [1,1,10], [1,1,11], [1,1,12], [1,1,13], [1,1,14], [1,1,15], [1,2,2],
  [1,2,3], [1,2,4], [1,2,5], [1,2,6], [1,2,7], [1,2,8], [1,2,9], [1,2,10],
  [1,2,11], [1,2,12], [1,2,13], [1,3,3], [1,3,4], [1,3,5], [1,3,6], [1,3,7],
  [1,3,8], [1,3,9], [1,3,10], [1,3,11], [1,3,12], [1,3,13], [1,4,4], [1,4,5],
  [1,4,6], [1,4,7], [1,4,8], [1,4,9], [1,4,10], [1,4,11], [1,5,5], [1,5,6],
  [1,5,7], [1,5,8], [1,5,9], [1,5,10], [1,5,11], [1,6,6], [1,6,7], [1,6,8],
  [1,6,9], [1,7,7], [1,7,8], [1,7,9], [2,2,2], [2,2,3], [2,2,4], [2,2,5],
  [2,2,6], [2,2,7], [2,2,8], [2,2,9], [2,2,10], [2,2,11], [2,3,3], [2,3,4],
  [2,3,5], [2,3,6], [2,3,7], [2,3,8], [2,3,9], [2,3,10], [2,3,11], [2,4,4],
  [2,4,5], [2,4,6], [2,4,7], [2,4,8], [2,4,9], [2,5,5], [2,5,6], [2,5,7],
  [2,5,8], [2,5,9], [2,6,6], [2,6,7], [2,7,7], [3,3,3], [3,3,4], [3,3,5],
  [3,3,6], [3,3,7], [3,3,8], [3,3,9], [3,3,10], [3,3,11], [3,4,4], [3,4,5],
  [3,4,6], [3,4,7], [3,4,8], [3,4,9], [3,5,5], [3,5,6], [3,5,7], [3,5,8],
  [3,5,9], [3,6,6], [3,6,7], [3,7,7], [4,4,4], [4,4,5], [4,4,6], [4,4,7],
  [4,5,5], [4,5,6], [4,5,7], [5,5,5], [5,5,6], [5,5,7], [0,0,0,0], [0,0,0,1],
  [0,0,0,2], [0,0,0,3], [0,0,0,4], [0,0,0,5], [0,0,0,6], [0,0,0,7], [0,0,0,8], [0,0,0,9],
  [0,0,0,10], [0,0,0,11], [0,0,0,12], [0,0,0,13], [0,0,1,1], [0,0,1,2], [0,0,1,3], [0,0,1,4],
  [0,0,1,5], [0,0,1,6], [0,0,1,7], [0,0,1,8], [0,0,1,9], [0,0,1,10], [0,0,1,11], [0,0,1,12],
  [0,0,1,13], [0,0,2,2], [0,0,2,3], [0,0,2,4], [0,0,2,5], [0,0,2,6], [0,0,2,7], [0,0,2,8],
  [0,0,2,9], [0,0,2,10], [0,0,2,11], [0,0,3,3], [0,0,3,4], [0,0,3,5], [0,0,3,6], [0,0,3,7],
  [0,0,3,8], [0,0,3,9], [0,0,3,10], [0,0,3,11], [0,0,4,4], [0,0,4,5], [0,0,4,6], [0,0,4,7],
  [0,0,4,8], [0,0,4,9], [0,0,5,5], [0,0,5,6], [0,0,5,7], [0,0,5,8], [0,0,5,9], [0,0,6,6],
  [0,0,6,7], [0,0,7,7], [0,1,1,1], [0,1,1,2], [0,1,1,3], [0,1,1,4], [0,1,1,5], [0,1,1,6],
  [0,1,1,7], [0,1,1,8], [0,1,1,9], [0,1,1,10], [0,1,1,11], [0,1,1,12], [0,1,1,13], [0,1,2,2],
  [0,1,2,3], [0,1,2,4], [0,1,2,5], [0,1,2,6], [0,1,2,7], [0,1,2,8], [0,1,2,9], [0,1,2,10],
  [0,1,2,11], [0,1,3,3], [0,1,3,4], [0,1,3,5], [0,1,3,6], [0,1,3,7], [0,1,3,8], [0,1,3,9],
  [0,1,3,10], [0,1,3,11], [0,1,4,4], [0,1,4,5], [0,1,4,6], [0,1,4,7], [0,1,4,8], [0,1,4,9],
  [0,1,5,5], [0,1,5,6], [0,1,5,7], [0,1,5,8], [0,1,5,9], [0,1,6,6], [0,1,6,7], [0,1,7,7],
  [0,2,2,2], [0,2,2,3], [0,2,2,4], [0,2,2,5], [0,2,2,6], [0,2,2,7], [0,2,2,8], [0,2,2,9],
  [0,2,3,3], [0,2,3,4], [0,2,3,5], [0,2,3,6], [0,2,3,7], [0,2,3,8], [0,2,3,9], [0,2,4,4],
  [0,2,4,5], [0,2,4,6], [0,2,4,7], [0,2,5,5], [0,2,5,6], [0,2,5,7], [0,3,3,3], [0,3,3,4],
  [0,3,3,5], [0,3,3,6], [0,3,3,7], [0,3,3,8], [0,3,3,9], [0,3,4,4], [0,3,4,5], [0,3,4,6],
  [0,3,4,7], [0,3,5,5], [0,3,5,6], [0,3,5,7], [0,4,4,4], [0,4,4,5], [0,4,5,5], [0,5,5,5],
  [1,1,1,1], [1,1,1,2], [1,1,1,3], [1,1,1,4], [1,1,1,5], [1,1,1,6], [1,1,1,7], [1,1,1,8],
  [1,1,1,9], [1,1,1,10], [1,1,1,11], [1,1,1,12], [1,1,1,13], [1,1,2,2], [1,1,2,3], [1,1,2,4],
  [1,1,2,5], [1,1,2,6], [1,1,2,7], [1,1,2,8], [1,1,2,9], [1,1,2,10], [1,1,2,11], [1,1,3,3],
  [1,1,3,4], [1,1,3,5], [1,1,3,6], [1,1,3,7], [1,1,3,8], [1,1,3,9], [1,1,3,10], [1,1,3,11],
  [1,1,4,4], [1,1,4,5], [1,1,4,6], [1,1,4,7], [1,1,4,8], [1,1,4,9], [1,1,5,5], [1,1,5,6],
  [1,1,5,7], [1,1,5,8], [1,1,5,9], [1,1,6,6], [1,1,6,7], [1,1,7,7], [1,2,2,2], [1,2,2,3],
  [1,2,2,4], [1,2,2,5], [1,2,2,6], [1,2,2,7], [1,2,2,8], [1,2,2,9], [1,2,3,3], [1,2,3,4],
  [1,2,3,5], [1,2,3,6], [1,2,3,7], [1,2,3,8], [1,2,3,9], [1,2,4,4], [1,2,4,5], [1,2,4,6],
  [1,2,4,7], [1,2,5,5], [1,2,5,6], [1,2,5,7], [1,3,3,3], [1,3,3,4], [1,3,3,5], [1,3,3,6],
  [1,3,3,7], [1,3,3,8], [1,3,3,9], [1,3,4,4], [1,3,4,5], [1,3,4,6], [1,3,4,7], [1,3,5,5],
  [1,3,5,6], [1,3,5,7], [1,4,4,4], [1,4,4,5], [1,4,5,5], [1,5,5,5], [2,2,2,2], [2,2,2,3],
  [2,2,2,4], [2,2,2,5], [2,2,2,6], [2,2,2,7], [2,2,3,3], [2,2,3,4], [2,2,3,5], [2,2,3,6],
  [2,2,3,7], [2,2,4,4], [2,2,4,5], [2,2,5,5], [2,3,3,3], [2,3,3,4], [2,3,3,5], [2,3,3,6],
  [2,3,3,7], [2,3,4,4], [2,3,4,5], [2,3,5,5], [3,3,3,3], [3,3,3,4], [3,3,3,5], [3,3,3,6],
  [3,3,3,7], [3,3,4,4], [3,3,4,5], [3,3,5,5]
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem words4_eq : words4=wordsLit4 := by decide +kernel

set_option maxRecDepth 100000 in
theorem length_words4 : words4.length=580 := by rw [words4_eq]; decide +kernel
set_option maxRecDepth 100000 in
theorem all_valid4 : words4.all valid=true := by rw [words4_eq]; decide +kernel
theorem listed_valid4 {w : List ℕ} (h:w∈words4) : valid w=true := List.all_eq_true.mp all_valid4 w h
set_option maxRecDepth 100000 in
theorem all_short4 : words4.all (fun w=>decide (w.length≤4))=true := by rw [words4_eq]; decide +kernel
theorem length_le4 {w : List ℕ} (h:w∈words4) : w.length≤4 :=
  of_decide_eq_true (List.all_eq_true.mp all_short4 w h)

def indexedWord4 (i : Fin 580) : List ℕ := words4.get ⟨i.val, by rw [length_words4]; exact i.isLt⟩
theorem indexedWord4_mem (i : Fin 580) : indexedWord4 i ∈ words4 := List.get_mem ..

set_option maxRecDepth 100000 in
/-- The degree-three list is the first 318 entries, in the same order. -/
theorem words4_take : words4.take 318=words := by
  rw [words4_eq,←Frontier318WordCache.linked]; decide +kernel

theorem words_sub {w : List ℕ} (h:w∈words) : w∈words4 := by
  rw [←words4_take] at h; exact List.mem_of_mem_take h

theorem indexedWord4_low (i : Fin 318) : indexedWord4 ⟨i.val,by omega⟩=indexedWord i := by
  have h1 : i.val<words.length := by rw [length_words]; exact i.isLt
  have h2 : i.val<words4.length := by rw [length_words4]; omega
  have e : words[i.val]?=words4[i.val]? := by
    rw [←words4_take,List.getElem?_take]; simp [i.isLt]
  rw [List.getElem?_eq_getElem h1,List.getElem?_eq_getElem h2] at e
  simpa only [indexedWord4,indexedWord,List.get_eq_getElem] using (Option.some.inj e).symm

/-- Base-21 code of a word; it is strictly increasing along `words4`. -/
def code4 (w : List ℕ) : ℕ := w.foldl (fun k c=>21*k+c+1) 0

def increasing : List ℕ → Bool
  | a::b::t => decide (a<b) && increasing (b::t)
  | _ => true

theorem increasing_pairwise : ∀ l : List ℕ,increasing l=true → l.Pairwise (·<·)
  | [],_ => List.Pairwise.nil
  | [a],_ => List.pairwise_singleton _ _
  | a::b::t,h => by
    simp only [increasing,Bool.and_eq_true,decide_eq_true_eq] at h
    have ih:=increasing_pairwise (b::t) h.2
    refine List.pairwise_cons.mpr ⟨?_,ih⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp ih).1 x hx)

set_option maxRecDepth 100000 in
theorem codes_increasing : increasing (words4.map code4)=true := by rw [words4_eq]; decide +kernel

theorem nodup_words4 : words4.Nodup :=
  List.Nodup.of_map code4 ((increasing_pairwise _ codes_increasing).imp fun h=>ne_of_lt h)

theorem indexedWord4_injective : Function.Injective indexedWord4 := by
  intro i j h
  have := (List.Nodup.get_inj_iff nodup_words4).mp h
  exact Fin.ext (by simpa using congrArg Fin.val this)

#print axioms words4_eq
#print axioms length_words4
#print axioms indexedWord4_low
#print axioms indexedWord4_injective
end FrontierWords

namespace Frontier580WordCache
open FrontierWords
/-- The word list as an array built with `Array.mk`, so that `toList` costs nothing in the kernel. -/
def cache : Array (List ℕ) := Array.mk wordsLit4
theorem linked : cache.toList=words4 := words4_eq.symm
theorem entry (i : Fin 580) : (cache[i.val]?).getD []=indexedWord4 i := by
  have h:=congrArg (fun l:List (List ℕ)=>(l[i.val]?).getD []) linked
  have hi:i.val<words4.length := by rw [length_words4]; exact i.isLt
  simpa [indexedWord4,List.get_eq_getElem,hi] using h
#print axioms entry
end Frontier580WordCache
