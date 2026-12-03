/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierPriceVM5Data
namespace FrontierPriceVM5Tiles
open Frontier580Finite5 Frontier580ProductHelper FrontierPriceVM5
def cut (s k : ℕ) (xs : List ℤ) := (xs.drop s).take k
def leftPart (a : FortyBoxArray.Rows) (s k : ℕ) := ((a.toList.drop s).take k).map Array.toList
def rightPart (c : FortyBoxArray.Rows) (s k : ℕ) := (c.toList.map Array.toList).map (cut s k)
def okPart (a c : FortyBoxArray.Rows) (w s k : ℕ) : Bool :=
  let xs := leftPart a s k
  xs.all (fun r => Nat.beq r.length w) &&
    eqMatIntH (rightPart c s k) (transposeLH w xs)
private theorem cut_at (xs : List ℤ) (s k j : ℕ) (hj : j < k) :
    (cut s k xs).getD j 0 = xs.getD (s+j) 0 := by
  simp only [cut,List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hj,List.getElem?_drop]
private theorem right_get (c : FortyBoxArray.Rows) (s k i : ℕ) :
    (rightPart c s k).getD i [] = cut s k ((c.toList.map Array.toList).getD i []) := by
  simp only [rightPart,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases c.toList[i]? <;> simp [cut]
private theorem left_get (a : FortyBoxArray.Rows) (s k j : ℕ) (hj : j < k) :
    (leftPart a s k).getD j [] = (a.toList.map Array.toList).getD (s+j) [] := by
  simp only [leftPart,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_take_of_lt hj,List.getElem?_drop]
theorem part_sound {a c : FortyBoxArray.Rows} {w s k : ℕ} (h : okPart a c w s k = true)
    (i j : ℕ) (hj : j < k) : FortyBoxRitzInt.get c i (s+j) = FortyBoxRitzInt.get a (s+j) i := by
  simp only [okPart,Bool.and_eq_true] at h
  have hr : ∀ row ∈ leftPart a s k, row.length = w :=
    fun r hr => Nat.beq_eq.mp (List.all_eq_true.mp h.1 r hr)
  have he := eqMatIntH_eq h.2
  rw [get_eq_getDH,get_eq_getDH]
  rw [← cut_at _ s k j hj, ← right_get, he, transposeLH_getD w _ hr, left_get _ s k j hj]
end FrontierPriceVM5Tiles
