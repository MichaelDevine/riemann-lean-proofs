/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   A positive-pivot, nearest-integer trial Cholesky in column storage. -/
import RitzRoundingSound
noncomputable section
open scoped BigOperators
namespace FortyBoxCholesky
open FortyBoxRitzInt
abbrev IMat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
def readCell {n : ℕ} (cs : Array (Array ℤ)) (i : Fin n) (j : ℕ) : ℤ :=
  ((cs[j]?).getD #[])[i.val]?.getD 0

def pre {n : ℕ} (cs : Array (Array ℤ)) (i j : Fin n) :=
  ∑ k∈Finset.range j.val,readCell cs i k*readCell cs j k

def pivot (v : ℤ) : ℤ := max 1 (Nat.sqrt v.toNat : ℤ)
def column {n : ℕ} (a : IMat n) (cs : Array (Array ℤ)) (j : Fin n) : Array ℤ :=
  let d:=pivot (a j j-pre cs j j)
  Array.ofFn fun i:Fin n=>if i<j then 0 else if i=j then d else nearest (a i j-pre cs i j) d

def prefixes {n : ℕ} (a : IMat n) : ℕ→Array (Array ℤ)
  | 0 => #[]
  | k+1 =>
    let cs:=prefixes a k
    if h:k<n then cs.push (column a cs ⟨k,h⟩) else cs

def lower {n : ℕ} (a : IMat n) : IMat n := fun i j=>readCell (prefixes a n) i j

theorem length_prefix {n : ℕ} (a : IMat n) (k : ℕ) (hk : k≤n) : (prefixes a k).size=k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [prefixes,dif_pos (show k<n by omega),Array.size_push,ih (by omega)]

theorem read_next {n : ℕ} (a : IMat n) (k : ℕ) (hk : k<n) (i : Fin n) (j : ℕ) (hj:j<k) :
    readCell (prefixes a (k+1)) i j=readCell (prefixes a k) i j := by
  have h:j<(prefixes a k).size := by rw [length_prefix a k hk.le]; exact hj
  simp only [prefixes,dif_pos hk,readCell,Array.getElem?_push,if_neg (ne_of_lt h)]

theorem stable {n : ℕ} (a : IMat n) (lo hi : ℕ) (h : lo≤hi) (hn : hi≤n)
    (i : Fin n) (j : ℕ) (hj : j<lo) :
    readCell (prefixes a hi) i j=readCell (prefixes a lo) i j := by
  induction hi with
  | zero => omega
  | succ hi ih =>
    by_cases he:lo=hi+1
    · rw [he]
    · rw [read_next a hi (by omega) i j (by omega)]
      exact ih (by omega) (by omega)

theorem read_column {n : ℕ} (a : IMat n) (i j : Fin n) :
    lower a i j = if i<j then 0 else if i=j then pivot (a j j-pre (prefixes a j.val) j j)
      else nearest (a i j-pre (prefixes a j.val) i j) (pivot (a j j-pre (prefixes a j.val) j j)) := by
  unfold lower
  rw [stable a (j.val+1) n (by omega) le_rfl i j.val (by omega)]
  have hl:=length_prefix a j.val j.isLt.le
  simp only [prefixes,dif_pos j.isLt,readCell,Array.getElem?_push,hl,ite_true,Option.getD_some,column,Array.getElem?_ofFn,dif_pos i.isLt]

def dotBefore {n : ℕ} (l : IMat n) (i j : Fin n) : ℤ :=
  ∑ k:Fin j.val,l i ⟨k.val,lt_trans k.isLt j.isLt⟩*l j ⟨k.val,lt_trans k.isLt j.isLt⟩

theorem pre_eq {n : ℕ} (a : IMat n) (i j : Fin n) : pre (prefixes a j.val) i j=dotBefore (lower a) i j := by
  unfold pre dotBefore
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl; intro k _
  have h (u : Fin n) := stable a j.val n j.isLt.le le_rfl u k.val k.isLt
  exact congrArg₂ (·*·) (h i).symm (h j).symm

theorem formula {n : ℕ} (a : IMat n) (i j : Fin n) :
    lower a i j = if i<j then 0 else if i=j then pivot (a j j-dotBefore (lower a) j j)
      else nearest (a i j-dotBefore (lower a) i j) (pivot (a j j-dotBefore (lower a) j j)) := by
  rw [read_column,pre_eq,pre_eq]

theorem triangular {n : ℕ} (a : IMat n) (i j : Fin n) (h:i<j) : lower a i j=0 := by
  rw [formula,if_pos h]

theorem diagonal {n : ℕ} (a : IMat n) (j : Fin n) : lower a j j=pivot (a j j-dotBefore (lower a) j j) := by
  rw [formula,if_neg (lt_irrefl _),if_pos rfl]

theorem pos {n : ℕ} (a : IMat n) (j : Fin n) : 0<lower a j j := by
  rw [diagonal,pivot]; exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)

#print axioms formula
end FortyBoxCholesky
end
