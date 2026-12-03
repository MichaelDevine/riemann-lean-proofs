/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   `O(N^2)` row-wise verification of `tabKDist`, `tabM1Dist`, `tabP3Dist`, `tabP4Dist`, `tabP5Dist`,
   and symmetry of `tabKDist` and `tabM1Dist`. Apache-2.0. -/
import DistinctTrialYZ5
import DistinctTrialKMP5
import FrontierDistinctAssembly5
import Frontier580ProductHelper
namespace DistinctLinKMP5
open Frontier580Finite5 FrontierDistinctAssembly5 DistinctTrial5 Frontier580ProductHelper
open Frontier318Linear (row item)
open FortyBoxArray (read)

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def addDiag00 (c00 : ℤ) (rIdx : ℕ) : List ℤ → List ℤ
  | x :: xs => (if Nat.beq rIdx 0 then Int.add c00 x else x) :: xs
  | [] => []

theorem addDiag00_getD (c00 : ℤ) (rIdx k : ℕ) (l : List ℤ) (hk : k < l.length) :
    (addDiag00 c00 rIdx l).getD k 0 = (if rIdx = 0 ∧ k = 0 then c00 else 0) + l.getD k 0 := by
  cases l with
  | nil => simp at hk
  | cons x xs =>
    cases k with
    | zero =>
      simp only [addDiag00, List.getD_cons_zero, and_true]
      by_cases hr : rIdx = 0 <;> simp [hr, Int.add_def]
    | succ k' =>
      simp only [addDiag00, List.getD_cons_succ, Nat.succ_ne_zero, and_false, ↓reduceIte, zero_add]

def zipAddI : List ℤ → List ℤ → List ℤ
  | a :: as, b :: bs => Int.add a b :: zipAddI as bs
  | _, _ => []

def zipSubI : List ℤ → List ℤ → List ℤ
  | a :: as, b :: bs => Int.sub a b :: zipSubI as bs
  | _, _ => []

theorem zipAddI_len : ∀ (l1 l2 : List ℤ), l1.length = 580 → l2.length = 580 → (zipAddI l1 l2).length = 580
  | l1, l2, h1, h2 => by
    have : ∀ a b : List ℤ, a.length = b.length → (zipAddI a b).length = a.length := by
      intro a; induction a with
      | nil => intro b _; simp [zipAddI]
      | cons _ as ih => intro b hb; cases b with | nil => simp at hb | cons _ bs => simp [zipAddI, ih bs (by simpa using hb)]
    rw [this l1 l2 (by omega), h1]

theorem zipSubI_len : ∀ (l1 l2 : List ℤ), l1.length = 580 → l2.length = 580 → (zipSubI l1 l2).length = 580
  | l1, l2, h1, h2 => by
    have : ∀ a b : List ℤ, a.length = b.length → (zipSubI a b).length = a.length := by
      intro a; induction a with
      | nil => intro b _; simp [zipSubI]
      | cons _ as ih => intro b hb; cases b with | nil => simp at hb | cons _ bs => simp [zipSubI, ih bs (by simpa using hb)]
    rw [this l1 l2 (by omega), h1]

theorem zipAddI_getD : ∀ (l1 l2 : List ℤ) (k : ℕ), k < l1.length → k < l2.length →
    (zipAddI l1 l2).getD k 0 = l1.getD k 0 + l2.getD k 0
  | [], _, _, h1, _ => absurd h1 (by simp)
  | _ :: _, [], _, _, h2 => absurd h2 (by simp)
  | _ :: _, _ :: _, 0, _, _ => by simp only [zipAddI, List.getD_cons_zero]; rfl
  | _ :: l1, _ :: l2, k + 1, h1, h2 => by
    simp only [zipAddI, List.getD_cons_succ]
    exact zipAddI_getD l1 l2 k (by simpa using h1) (by simpa using h2)

theorem zipSubI_getD : ∀ (l1 l2 : List ℤ) (k : ℕ), k < l1.length → k < l2.length →
    (zipSubI l1 l2).getD k 0 = l1.getD k 0 - l2.getD k 0
  | [], _, _, h1, _ => absurd h1 (by simp)
  | _ :: _, [], _, _, h2 => absurd h2 (by simp)
  | _ :: _, _ :: _, 0, _, _ => by simp only [zipSubI, List.getD_cons_zero]; rfl
  | _ :: l1, _ :: l2, k + 1, h1, h2 => by
    simp only [zipSubI, List.getD_cons_succ]
    exact zipSubI_getD l1 l2 k (by simpa using h1) (by simpa using h2)

def checkAffRows (isAdd : Bool) (c00 : ℤ) : ℕ → List (Array ℤ) → List (Array ℤ) → List (Array ℤ) → ℕ → Bool
  | _, _, _, _, 0 => true
  | rIdx, rt :: ts, ra :: as, rb :: bs, k + 1 =>
    let la := ra.toList
    let lb := rb.toList
    let base := if isAdd then zipAddI la lb else zipSubI la lb
    Nat.beq la.length 580 && Nat.beq lb.length 580 &&
    eqListIntH rt.toList (addDiag00 c00 rIdx base) &&
    checkAffRows isAdd c00 (rIdx + 1) ts as bs k
  | _, _, _, _, _ + 1 => false

theorem checkAffRows_get (isAdd : Bool) (c00 : ℤ) :
    ∀ (rIdx : ℕ) (ts as bs : List (Array ℤ)) (L k : ℕ),
      checkAffRows isAdd c00 rIdx ts as bs L = true → k < L →
      let la := ((as[k]?).getD #[]).toList
      let lb := ((bs[k]?).getD #[]).toList
      la.length = 580 ∧ lb.length = 580 ∧
      ((ts[k]?).getD #[]).toList = addDiag00 c00 (rIdx + k) (if isAdd then zipAddI la lb else zipSubI la lb)
  | _, _, _, _, 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _, [], _, _, _ + 1, _, h, _ => by simp [checkAffRows] at h
  | _, _ :: _, [], _, _ + 1, _, h, _ => by simp [checkAffRows] at h
  | _, _ :: _, _ :: _, [], _ + 1, _, h, _ => by simp [checkAffRows] at h
  | rIdx, _ :: _, _ :: _, _ :: _, _ + 1, 0, h, _ => by
    simp only [checkAffRows, Bool.and_eq_true, Nat.beq_eq, Nat.add_zero] at h
    exact ⟨h.1.1.1, h.1.1.2, eqListIntH_eq h.1.2⟩
  | rIdx, _ :: ts, _ :: as, _ :: bs, L + 1, k + 1, h, hk => by
    simp only [checkAffRows, Bool.and_eq_true] at h
    have ih := checkAffRows_get isAdd c00 (rIdx + 1) ts as bs L k h.2 (by omega)
    rw [show rIdx + 1 + k = rIdx + (k + 1) by omega] at ih
    exact ih

def c_neg_den5 : ℤ := -881789991182100000000000000000000
def c_denDist5 : ℤ := 1763579982364200000000000000000000
def c_w3_denDist5 : ℤ := 587859994121400000000000000000000
def c_w4_denDist5 : ℤ := 440894995591050000000000000000000


theorem affSliceJoin (add : Bool) (c : ℤ) (idx : ℕ) (a b : ℕ) (xs ys zs : List (Array ℤ))
    (hl : checkAffRows add c idx xs ys zs a = true)
    (hr : checkAffRows add c (idx+a) (xs.drop a) (ys.drop a) (zs.drop a) b = true) :
    checkAffRows add c idx xs ys zs (a+b) = true := by
  induction a generalizing idx xs ys zs with
  | zero => simpa only [Nat.zero_add, Nat.add_zero, List.drop_zero] using hr
  | succ a ih =>
    rcases xs with _ | ⟨hdxs, xs⟩
    · simp [checkAffRows] at hl
    rcases ys with _ | ⟨hdys, ys⟩
    · simp [checkAffRows] at hl
    rcases zs with _ | ⟨hdzs, zs⟩
    · simp [checkAffRows] at hl
    simp only [Nat.succ_add, checkAffRows, Bool.and_eq_true] at hl ⊢
    refine ⟨hl.1, ih (Nat.succ idx) xs ys zs hl.2 ?_⟩
    simpa only [Nat.succ_add, Nat.add_succ, List.drop_succ_cons] using hr

def affBatch (add : Bool) (c : ℤ) (xs ys zs : FortyBoxArray.Rows) (start len : ℕ) : Bool :=
  checkAffRows add c start (xs.toList.drop start) (ys.toList.drop start) (zs.toList.drop start) len

theorem affBatchJoin (add : Bool) (c : ℤ) (xs ys zs : FortyBoxArray.Rows) (start a b : ℕ)
    (hl : affBatch add c xs ys zs start a = true)
    (hr : affBatch add c xs ys zs (start+a) b = true) :
    affBatch add c xs ys zs start (a+b) = true := by
  unfold affBatch at hl hr ⊢
  apply affSliceJoin add c start a b _ _ _ hl
  simpa only [List.drop_drop] using hr

end
end DistinctLinKMP5
