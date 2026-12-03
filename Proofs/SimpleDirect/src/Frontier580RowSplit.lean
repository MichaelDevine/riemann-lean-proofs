/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Exact concatenation of disjoint consecutive rows in packed integer certificates. -/
import Frontier580ProductHelper
namespace Frontier580RowSplit
open Frontier580ProductHelper

private theorem pack_append (b : ℤ) (w bound : ℕ)
    (k l : ℕ) (xs : List (Array ℤ)) (ys : List ℤ)
    (h₁ : checkPackSliceH b w bound xs ys k = true)
    (h₂ : checkPackSliceH b w bound (xs.drop k) (ys.drop k) l = true) :
    checkPackSliceH b w bound xs ys (k + l) = true := by
  induction k generalizing xs ys with
  | zero => simpa using h₂
  | succ k ih =>
    cases xs with
    | nil => simp [checkPackSliceH] at h₁
    | cons x xs =>
      cases ys with
      | nil => simp [checkPackSliceH] at h₁
      | cons y ys =>
        rw [Nat.succ_add, checkPackSliceH, Bool.and_eq_true] at ⊢
        rw [checkPackSliceH, Bool.and_eq_true] at h₁
        exact ⟨h₁.1, ih xs ys h₁.2 (by simpa using h₂)⟩

private theorem dot_append (b : ℤ) (n w ba bc : ℕ) (pb : List ℤ)
    (k l : ℕ) (xs ys : List (Array ℤ))
    (h₁ : checkDotSliceH b n w ba bc pb xs ys k = true)
    (h₂ : checkDotSliceH b n w ba bc pb (xs.drop k) (ys.drop k) l = true) :
    checkDotSliceH b n w ba bc pb xs ys (k + l) = true := by
  induction k generalizing xs ys with
  | zero => simpa using h₂
  | succ k ih =>
    cases xs with
    | nil => simp [checkDotSliceH] at h₁
    | cons x xs =>
      cases ys with
      | nil => simp [checkDotSliceH] at h₁
      | cons y ys =>
        rw [Nat.succ_add, checkDotSliceH, Bool.and_eq_true] at ⊢
        rw [checkDotSliceH, Bool.and_eq_true] at h₁
        exact ⟨h₁.1, ih xs ys h₁.2 (by simpa using h₂)⟩

theorem pack (bits w bb k l start : ℕ) (b : FortyBoxArray.Rows) (pb : List ℤ)
    (left : runPackBatchH bits w bb k start b pb = true)
    (right : runPackBatchH bits w bb l (start+k) b pb = true) :
    runPackBatchH bits w bb (k+l) start b pb = true := by
  rw [runPackBatchH_eq] at left right ⊢
  apply pack_append _ _ _ _ _ _ _ left
  simpa only [List.drop_drop] using right

theorem dot (bits n w ba bc k l start : ℕ) (pb : List ℤ) (a c : FortyBoxArray.Rows)
    (left : runDotBatchH bits n w ba bc k start pb a c = true)
    (right : runDotBatchH bits n w ba bc l (start+k) pb a c = true) :
    runDotBatchH bits n w ba bc (k+l) start pb a c = true := by
  rw [runDotBatchH_eq] at left right ⊢
  apply dot_append _ _ _ _ _ _ _ _ _ _ left
  simpa only [List.drop_drop] using right
end Frontier580RowSplit
