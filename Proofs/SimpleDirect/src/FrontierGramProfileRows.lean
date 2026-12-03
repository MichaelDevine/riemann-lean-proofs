/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   The listed 146 detectors share 23 prime-mark labels. The exponents and
   rational coefficients in a Mellin functional depend only on the labels. -/
import FrontierGramCollect
import FrontierDetectors

namespace FrontierGramCollect
open FrontierDetectors

def labels : Array (List ℕ) := #[[],[1],[2],[3],[4],[5],[1, 1],[1, 2],[2, 2],[1, 3],[6],[7],[8],[9],[10],[1, 4],[2, 3],[1, 5],[2, 4],[3, 3],[1, 6],[2, 5],[3, 4]]
def labelCodes : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,2,2,2,2,2,2,3,3,3,3,3,3,4,4,4,4,4,4,5,5,5,5,5,5,6,6,6,6,7,7,7,7,8,8,8,8,9,9,9,9,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5,10,10,10,10,10,11,11,11,11,11,12,12,12,12,12,13,13,13,13,13,14,14,14,14,14,6,6,6,7,7,7,8,8,8,9,9,9,15,15,15,15,16,16,16,16,17,17,17,17,18,18,18,18,19,19,19,19,20,20,20,20,21,21,21,21,22,22,22,22]
def label (i : Fin 23) : List ℕ := labels[i.val]'(by exact i.isLt)
def labelCode (i : Fin 146) : Fin 23 :=
  ⟨labelCodes[i.val]'(by exact i.isLt), (by revert i; decide +kernel)⟩
private theorem label_ok : ∀ i : Fin 146, label (labelCode i)=(row i).1 := by decide +kernel
def profiles : Array (Array Coeffs) := Array.ofFn fun a : Fin 23 =>
  Array.ofFn fun b : Fin 23 => compact (label a) (label b)
def readAt {α : Type} [Inhabited α] (xs : Array (Array α)) (i j : ℕ) : α :=
  (((xs[i]?).getD #[])[j]?).getD default
theorem readAt_tab {α : Type} [Inhabited α] {m n : ℕ} (f : Fin m → Fin n → α) (i : Fin m) (j : Fin n) :
    readAt (Array.ofFn (fun k=>Array.ofFn (f k))) i.val j.val=f i j := by
  simp [readAt,Array.getElem?_ofFn,i.isLt,j.isLt]
def entry (p : Array (Array Coeffs)) (i j : Fin 146) : ℚ :=
  (readAt p (labelCode i).val (labelCode j).val).pair (price (row i).2 (row j).2 theta)
theorem entry_ok (i j : Fin 146) : entry profiles i j=gramAt i j := by
  unfold entry profiles
  rw [readAt_tab,compact_correct,label_ok,label_ok]
  rfl

def rowsBy (f : ℚ → ℤ) : Array (Array ℤ) :=
  let p := profiles
  Array.ofFn fun i : Fin 146 => Array.ofFn fun j : Fin 146 => f (entry p i j)
theorem rowsBy_cell (f : ℚ → ℤ) (i j : Fin 146) :
    readAt (rowsBy f) i.val j.val=f (gramAt i j) := by
  unfold rowsBy
  rw [readAt_tab,entry_ok]
#print axioms rowsBy_cell
end FrontierGramCollect
