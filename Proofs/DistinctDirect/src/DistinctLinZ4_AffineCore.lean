/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   `O(N^2)` row-wise verification of `tabZ4Dist = 100 * sym_Z4 + scaleFwdToDen5 * (sRFwd + lRFwd)`. Apache-2.0. -/
import DistinctTrialYZ5
import DistinctBankData_Z4
import FrontierFwd5DataR
import Frontier580ProductHelper
namespace DistinctLinZ4
open Frontier580Finite5 DistinctTrial5 FrontierFwd5Data Frontier580ProductHelper
open Frontier318Linear (row item)
open FortyBoxArray (read)

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def combZRow : List ℤ → List ℤ → List ℤ → List ℤ
  | zb :: zbs, sr :: srs, lr :: lrs =>
    Int.add (Int.mul (.ofNat 100) zb) (Int.mul scaleFwdToDen5 (Int.add sr lr)) :: combZRow zbs srs lrs
  | _, _, _ => []

theorem combZRow_getD :
    ∀ (l1 l2 l3 : List ℤ) (k : ℕ),
      k < l1.length → k < l2.length → k < l3.length →
      (combZRow l1 l2 l3).getD k 0 = 100 * l1.getD k 0 + scaleFwdToDen5 * (l2.getD k 0 + l3.getD k 0)
  | [], _, _, _, h1, _, _ => absurd h1 (by simp)
  | _ :: _, [], _, _, _, h2, _ => absurd h2 (by simp)
  | _ :: _, _ :: _, [], _, _, _, h3 => absurd h3 (by simp)
  | _ :: _, _ :: _, _ :: _, 0, _, _, _ => by simp only [combZRow, List.getD_cons_zero]; rfl
  | _ :: l1, _ :: l2, _ :: l3, k + 1, h1, h2, h3 => by
    simp only [combZRow, List.getD_cons_succ]
    exact combZRow_getD l1 l2 l3 k (by simpa using h1) (by simpa using h2) (by simpa using h3)

def checkZRows : List (Array ℤ) → List (Array ℤ) → List (Array ℤ) → List (Array ℤ) → ℕ → Bool
  | _, _, _, _, 0 => true
  | rz :: zs, rzb :: zbs, rsr :: srs, rlr :: lrs, k + 1 =>
    let l1 := rzb.toList
    let l2 := rsr.toList
    let l3 := rlr.toList
    Nat.beq l1.length 580 && Nat.beq l2.length 580 && Nat.beq l3.length 580 &&
    eqListIntH rz.toList (combZRow l1 l2 l3) &&
    checkZRows zs zbs srs lrs k
  | _, _, _, _, _ + 1 => false

theorem checkZRows_get :
    ∀ (zs zbs srs lrs : List (Array ℤ)) (L k : ℕ),
      checkZRows zs zbs srs lrs L = true → k < L →
      let l1 := ((zbs[k]?).getD #[]).toList
      let l2 := ((srs[k]?).getD #[]).toList
      let l3 := ((lrs[k]?).getD #[]).toList
      l1.length = 580 ∧ l2.length = 580 ∧ l3.length = 580 ∧
      ((zs[k]?).getD #[]).toList = combZRow l1 l2 l3
  | _, _, _, _, 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | [], _, _, _, _ + 1, _, h, _ => by simp [checkZRows] at h
  | _ :: _, [], _, _, _ + 1, _, h, _ => by simp [checkZRows] at h
  | _ :: _, _ :: _, [], _, _ + 1, _, h, _ => by simp [checkZRows] at h
  | _ :: _, _ :: _, _ :: _, [], _ + 1, _, h, _ => by simp [checkZRows] at h
  | _ :: _, _ :: _, _ :: _, _ :: _, _ + 1, 0, h, _ => by
    simp only [checkZRows, Bool.and_eq_true, Nat.beq_eq] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, eqListIntH_eq h.1.2⟩
  | _ :: zs, _ :: zbs, _ :: srs, _ :: lrs, L + 1, k + 1, h, hk => by
    simp only [checkZRows, Bool.and_eq_true] at h
    exact checkZRows_get zs zbs srs lrs L k h.2 (by omega)


theorem affSliceJoin (a b : ℕ) (xs ys zs ws : List (Array ℤ))
    (hl : checkZRows xs ys zs ws a = true)
    (hr : checkZRows (xs.drop a) (ys.drop a) (zs.drop a) (ws.drop a) b = true) :
    checkZRows xs ys zs ws (a+b) = true := by
  induction a generalizing xs ys zs ws with
  | zero => simpa only [Nat.zero_add, Nat.add_zero, List.drop_zero] using hr
  | succ a ih =>
    rcases xs with _ | ⟨hdxs, xs⟩
    · simp [checkZRows] at hl
    rcases ys with _ | ⟨hdys, ys⟩
    · simp [checkZRows] at hl
    rcases zs with _ | ⟨hdzs, zs⟩
    · simp [checkZRows] at hl
    rcases ws with _ | ⟨hdws, ws⟩
    · simp [checkZRows] at hl
    simp only [Nat.succ_add, checkZRows, Bool.and_eq_true] at hl ⊢
    refine ⟨hl.1, ih xs ys zs ws hl.2 ?_⟩
    simpa only [Nat.succ_add, Nat.add_succ, List.drop_succ_cons] using hr

def affBatch (xs ys zs ws : FortyBoxArray.Rows) (start len : ℕ) : Bool :=
  checkZRows (xs.toList.drop start) (ys.toList.drop start) (zs.toList.drop start) (ws.toList.drop start) len

theorem affBatchJoin (xs ys zs ws : FortyBoxArray.Rows) (start a b : ℕ)
    (hl : affBatch xs ys zs ws start a = true)
    (hr : affBatch xs ys zs ws (start+a) b = true) :
    affBatch xs ys zs ws start (a+b) = true := by
  unfold affBatch at hl hr ⊢
  apply affSliceJoin a b _ _ _ _ hl
  simpa only [List.drop_drop] using hr

end
end DistinctLinZ4
