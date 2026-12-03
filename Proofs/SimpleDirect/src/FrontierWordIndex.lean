/- Michael Devine
   mike@circumjovial.com
   https://circumjovial.com
   Ordered ten-bin words in the native M10 degree-three certificate. -/
import Mathlib
namespace FrontierWords
def psi : ℚ := 99999999/100000000
def center (b : ℕ) : ℚ := (3*(b:ℚ)+2)/(3*(2*(b:ℚ)+1))
def weight (c : ℕ) := c/2+1
def cost (w : List ℕ) := (w.map weight).sum

def tuples : ℕ→ℕ→List (List ℕ)
  | 0,_ => [[]]
  | n+1,lo => ((List.range (20-lo)).map (lo+·)).flatMap
      (fun c => (tuples n c).map (c::·))
def words := ((List.range 4).flatMap (fun d=>tuples d 0)).filter (fun w=>decide (cost w≤10))
def valid (w : List ℕ) := w.all (·<20) && decide (cost w≤10)
set_option maxRecDepth 10000 in
theorem length_words : words.length=318 := by decide +kernel
set_option maxRecDepth 10000 in
theorem all_valid : words.all valid=true := by decide +kernel
theorem listed_valid {w : List ℕ} (h:w∈words) : valid w=true := List.all_eq_true.mp all_valid w h
def indexedWord (i : Fin 318) : List ℕ := words.get ⟨i.val, by rw [length_words]; exact i.isLt⟩
theorem indexedWord_mem (i : Fin 318) : indexedWord i ∈ words := List.get_mem ..

end FrontierWords
