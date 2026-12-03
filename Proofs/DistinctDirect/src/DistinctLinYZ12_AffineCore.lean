/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   `O(N^2)` row-wise linear checks for `tabY1Dist` and `tabZ2Dist`. Apache-2.0. -/
import DistinctTrialYZ5
import FrontierPriceTrialY5
import FrontierPriceTrialZ5
import DistinctBankData_ExY1
import DistinctBankData_ExZ2
import Frontier580ProductHelper
namespace DistinctLinYZ12
open Frontier580Finite5 FrontierPriceTrial5 DistinctTrial5 Frontier580ProductHelper
open Frontier318Linear (row item)
open FortyBoxArray (read)

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def add100Row : List ℤ → List ℤ → List ℤ
  | a :: as, b :: bs => Int.add a (Int.mul (.ofNat 100) b) :: add100Row as bs
  | _, _ => []

theorem add100Row_getD :
    ∀ (l1 l2 : List ℤ) (k : ℕ), k < l1.length → k < l2.length →
      (add100Row l1 l2).getD k 0 = l1.getD k 0 + 100 * l2.getD k 0
  | [], _, _, h1, _ => absurd h1 (by simp)
  | _ :: _, [], _, _, h2 => absurd h2 (by simp)
  | _ :: _, _ :: _, 0, _, _ => by simp only [add100Row, List.getD_cons_zero]; rfl
  | _ :: l1, _ :: l2, k + 1, h1, h2 => by
    simp only [add100Row, List.getD_cons_succ]
    exact add100Row_getD l1 l2 k (by simpa using h1) (by simpa using h2)

def checkAdd100 : List (Array ℤ) → List (Array ℤ) → List (Array ℤ) → ℕ → Bool
  | _, _, _, 0 => true
  | rt :: ts, ra :: as, rb :: bs, k + 1 =>
    let la := ra.toList
    let lb := rb.toList
    Nat.beq la.length 580 && Nat.beq lb.length 580 &&
    eqListIntH rt.toList (add100Row la lb) &&
    checkAdd100 ts as bs k
  | _, _, _, _ + 1 => false

theorem checkAdd100_get :
    ∀ (ts as bs : List (Array ℤ)) (L k : ℕ),
      checkAdd100 ts as bs L = true → k < L →
      let la := ((as[k]?).getD #[]).toList
      let lb := ((bs[k]?).getD #[]).toList
      la.length = 580 ∧ lb.length = 580 ∧ ((ts[k]?).getD #[]).toList = add100Row la lb
  | _, _, _, 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | [], _, _, _ + 1, _, h, _ => by simp [checkAdd100] at h
  | _ :: _, [], _, _ + 1, _, h, _ => by simp [checkAdd100] at h
  | _ :: _, _ :: _, [], _ + 1, _, h, _ => by simp [checkAdd100] at h
  | _ :: _, _ :: _, _ :: _, _ + 1, 0, h, _ => by
    simp only [checkAdd100, Bool.and_eq_true, Nat.beq_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, eqListIntH_eq h.1.2⟩
  | _ :: ts, _ :: as, _ :: bs, L + 1, k + 1, h, hk => by
    simp only [checkAdd100, Bool.and_eq_true] at h
    exact checkAdd100_get ts as bs L k h.2 (by omega)


theorem affSliceJoin (a b : ℕ) (xs ys zs : List (Array ℤ))
    (hl : checkAdd100 xs ys zs a = true)
    (hr : checkAdd100 (xs.drop a) (ys.drop a) (zs.drop a) b = true) :
    checkAdd100 xs ys zs (a+b) = true := by
  induction a generalizing xs ys zs with
  | zero => simpa only [Nat.zero_add, Nat.add_zero, List.drop_zero] using hr
  | succ a ih =>
    rcases xs with _ | ⟨hdxs, xs⟩
    · simp [checkAdd100] at hl
    rcases ys with _ | ⟨hdys, ys⟩
    · simp [checkAdd100] at hl
    rcases zs with _ | ⟨hdzs, zs⟩
    · simp [checkAdd100] at hl
    simp only [Nat.succ_add, checkAdd100, Bool.and_eq_true] at hl ⊢
    refine ⟨hl.1, ih xs ys zs hl.2 ?_⟩
    simpa only [Nat.succ_add, Nat.add_succ, List.drop_succ_cons] using hr

def affBatch (xs ys zs : FortyBoxArray.Rows) (start len : ℕ) : Bool :=
  checkAdd100 (xs.toList.drop start) (ys.toList.drop start) (zs.toList.drop start) len

theorem affBatchJoin (xs ys zs : FortyBoxArray.Rows) (start a b : ℕ)
    (hl : affBatch xs ys zs start a = true)
    (hr : affBatch xs ys zs (start+a) b = true) :
    affBatch xs ys zs start (a+b) = true := by
  unfold affBatch at hl hr ⊢
  apply affSliceJoin a b _ _ _ hl
  simpa only [List.drop_drop] using hr

end
end DistinctLinYZ12
