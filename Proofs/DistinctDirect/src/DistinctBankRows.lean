/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Restrict the strict sum-vector reduction to the exact slice being checked. -/
import DistinctBankHelper

namespace DistinctBankRows
open DistinctBankHelper

private theorem take_sums (bnd : ℕ) (xv : List ℤ) :
    ∀ (n : ℕ) (rs : List (Array ℤ)) (ss : List ℤ),
      checkYZSlice6 bnd xv rs (ss.take n) n = checkYZSlice6 bnd xv rs ss n
  | 0, rs, ss => by simp [checkYZSlice6]
  | _ + 1, [], [] => rfl
  | _ + 1, [], _ :: _ => rfl
  | _ + 1, _ :: _, [] => rfl
  | n + 1, r :: rs, s :: ss => by
    simp only [List.take_succ_cons, checkYZSlice6, take_sums bnd xv n rs ss]

def window (bnd : ℕ) (xv sums : List ℤ) (rs : List (Array ℤ)) (start len : ℕ) : Bool :=
  runYZBatchAux6 bnd xv ((sums.drop start).take len) (rs.drop start) len

theorem window_eq (bnd : ℕ) (xv sums : List ℤ) (rs : List (Array ℤ)) (start len : ℕ) :
    window bnd xv sums rs start len = checkYZSlice6 bnd xv (rs.drop start) (sums.drop start) len := by
  unfold window
  rw [runYZBatchAux6_eq, take_sums]

theorem full_eq (bnd : ℕ) (xv sums : List ℤ) (rs : List (Array ℤ)) (start len : ℕ) :
    runYZBatchAux6 bnd xv (sums.drop start) (rs.drop start) len = window bnd xv sums rs start len := by
  rw [runYZBatchAux6_eq, window_eq]

private theorem join_slices (bnd : ℕ) (xv : List ℤ) (k l : ℕ)
    (rs : List (Array ℤ)) (ss : List ℤ)
    (hl : checkYZSlice6 bnd xv rs ss k = true)
    (hr : checkYZSlice6 bnd xv (rs.drop k) (ss.drop k) l = true) :
    checkYZSlice6 bnd xv rs ss (k+l) = true := by
  induction k generalizing rs ss with
  | zero => simpa using hr
  | succ k ih =>
    cases rs with
    | nil => simp [checkYZSlice6] at hl
    | cons r rs =>
      cases ss with
      | nil => simp [checkYZSlice6] at hl
      | cons s ss =>
        rw [Nat.succ_add, checkYZSlice6, Bool.and_eq_true] at ⊢
        rw [checkYZSlice6, Bool.and_eq_true] at hl
        exact ⟨hl.1, ih rs ss hl.2 (by simpa using hr)⟩

theorem join (bnd : ℕ) (xv sums : List ℤ) (rs : List (Array ℤ)) (start a b : ℕ)
    (hl : window bnd xv sums rs start a = true)
    (hr : window bnd xv sums rs (start+a) b = true) :
    window bnd xv sums rs start (a+b) = true := by
  rw [window_eq] at hl hr ⊢
  apply join_slices _ _ _ _ _ _ hl
  simpa only [List.drop_drop] using hr

end DistinctBankRows
