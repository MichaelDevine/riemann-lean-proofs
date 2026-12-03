/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Work-balanced Cholesky verification shard `FrontierFwd5CholQR1_S5` for `FrontierFwd5CholQR1`. -/
import FrontierFwd5CholQR1Data
import Frontier318RowSurplus
import Frontier580RowSplit
namespace FrontierFwd5CholQR1_S5
open Frontier580 Frontier580Finite5 FrontierFwd5Data FrontierPriceFwd5
open Frontier580ProductHelper FrontierFwd5CholQR1
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512


private def intLeB (x y : ℤ) : Bool :=
  match Int.sub y x with
  | .ofNat _ => true
  | .negSucc _ => false

theorem intLeB_eq {x y : ℤ} (h : intLeB x y = true) : x ≤ y := by
  unfold intLeB at h
  cases hsub : Int.sub y x with
  | ofNat m =>
    have : 0 ≤ y - x := by change 0 ≤ Int.sub y x; rw [hsub]; exact Int.natCast_nonneg m
    linarith
  | negSucc _ => rw [hsub] at h; cases h

private def intAbsFast : ℤ → ℤ
  | .ofNat m => .ofNat m
  | .negSucc m => .ofNat (Nat.succ m)

private theorem intAbsFast_eq (x : ℤ) : intAbsFast x = |x| := by
  cases x with
  | ofNat m => simp [intAbsFast]
  | negSucc m => rw [intAbsFast, Int.abs_eq_natAbs]; rfl

def massListFast (s d : ℤ) : ℕ → List ℤ → List ℤ → ℤ
  | 0, _, _ => .ofNat 0
  | k + 1, a :: as, b :: bs => Int.add (intAbsFast (Int.sub (Int.mul s a) (Int.mul d b))) (massListFast s d k as bs)
  | k + 1, [], b :: bs => Int.add (intAbsFast (Int.mul d b)) (massListFast s d k [] bs)
  | k + 1, a :: as, [] => Int.add (intAbsFast (Int.mul s a)) (massListFast s d k as [])
  | _ + 1, [], [] => .ofNat 0

theorem massListFast_eq (s d : ℤ) : ∀ (m : ℕ) (as bs : List ℤ),
    massListFast s d m as bs = Frontier318Finite.massList s d m as bs
  | 0, _, _ => rfl
  | k + 1, a :: as, b :: bs => by
    change intAbsFast (s * a - d * b) + massListFast s d k as bs = _
    simp [Frontier318Finite.massList, intAbsFast_eq, massListFast_eq s d k]
  | k + 1, [], b :: bs => by
    change intAbsFast (d * b) + massListFast s d k [] bs = _
    simp [Frontier318Finite.massList, intAbsFast_eq, massListFast_eq s d k]
  | k + 1, a :: as, [] => by
    change intAbsFast (s * a) + massListFast s d k as [] = _
    simp [Frontier318Finite.massList, intAbsFast_eq, massListFast_eq s d k]
  | _ + 1, [], [] => rfl

def surplusRows (s d : ℤ) (m : ℕ) : ℕ → List (Array ℤ) → List (Array ℤ) → ℕ → Bool
  | _, _, _, 0 => true
  | i, ra :: ras, rg :: rgs, k + 1 =>
    let ma := ra.toList
    let mg := rg.toList
    intLeB (Int.add (.ofNat 1) (massListFast s d m ma mg))
      (Int.mul (.ofNat 2) (Int.sub (Int.mul s (ma[i]?.getD (.ofNat 0))) (Int.mul d (mg[i]?.getD (.ofNat 0))))) &&
      surplusRows s d m (Nat.succ i) ras rgs k
  | _, _, _, _ + 1 => false

theorem surplusRows_sound (s d : ℤ) (m : ℕ) :
    ∀ (idx : ℕ) (as gs : List (Array ℤ)) (L k : ℕ),
      surplusRows s d m idx as gs L = true → k < L →
      1 + Frontier318Finite.massList s d m (as.getD k #[]).toList (gs.getD k #[]).toList ≤
        2 * (s * Frontier318Linear.item (as.getD k #[]) (idx + k) - d * Frontier318Linear.item (gs.getD k #[]) (idx + k))
  | _, _, _, 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _, [], _, _ + 1, _, h, _ => by simp [surplusRows] at h
  | _, _ :: _, [], _ + 1, _, h, _ => by simp [surplusRows] at h
  | idx, ra :: _, rg :: _, _ + 1, 0, h, _ => by
    simp only [surplusRows, Bool.and_eq_true] at h
    have hle := intLeB_eq h.1
    rw [massListFast_eq] at hle
    change 1 + _ ≤ 2 * (s * _ - d * _) at hle
    simpa [Frontier318Linear.item, Array.getElem?_toList] using hle
  | idx, _ :: ras, _ :: rgs, L + 1, k + 1, h, hk => by
    simp only [surplusRows, Bool.and_eq_true] at h
    have ih := surplusRows_sound s d m (idx + 1) ras rgs L k h.2 (by omega)
    rw [show idx + 1 + k = idx + (k + 1) by omega] at ih
    simpa using ih

def checkGuardsFast (a g : FortyBoxArray.Rows) : Bool :=
  match forceIntH (Int.ofNat (2 ^ 118)), forceIntH dFwd5 with
  | .val s, .val d => surplusRows s d 579 0 a.toList g.toList 579
  | _, _ => false


theorem guardSliceJoin (s d : ℤ) (n idx a b : ℕ) (xs ys : List (Array ℤ))
    (hl : surplusRows s d n idx xs ys a = true)
    (hr : surplusRows s d n (idx+a) (xs.drop a) (ys.drop a) b = true) :
    surplusRows s d n idx xs ys (a+b) = true := by
  induction a generalizing idx xs ys with
  | zero => simpa only [Nat.zero_add, Nat.add_zero, List.drop_zero] using hr
  | succ a ih =>
    rcases xs with _ | ⟨x,xs⟩
    · simp [surplusRows] at hl
    rcases ys with _ | ⟨y,ys⟩
    · simp [surplusRows] at hl
    simp only [Nat.succ_add, surplusRows, Bool.and_eq_true] at hl ⊢
    refine ⟨hl.1, ih (Nat.succ idx) xs ys hl.2 ?_⟩
    simpa only [Nat.succ_add, Nat.add_succ, List.drop_succ_cons] using hr

def guardBatch (s d : ℤ) (n : ℕ) (xs ys : FortyBoxArray.Rows) (start len : ℕ) : Bool :=
  match forceIntH s, forceIntH d with
  | .val s', .val d' => surplusRows s' d' n start (xs.toList.drop start) (ys.toList.drop start) len
  | _, _ => false

theorem guardBatchJoin (s d : ℤ) (n : ℕ) (xs ys : FortyBoxArray.Rows) (start a b : ℕ)
    (hl : guardBatch s d n xs ys start a = true)
    (hr : guardBatch s d n xs ys (start+a) b = true) :
    guardBatch s d n xs ys start (a+b) = true := by
  unfold guardBatch at hl hr ⊢
  rw [forceIntH_eq, forceIntH_eq] at hl hr ⊢
  apply guardSliceJoin s d n start a b _ _ hl
  simpa only [List.drop_drop] using hr

theorem fullGuardBatch (xs ys : FortyBoxArray.Rows) : checkGuardsFast xs ys = guardBatch (Int.ofNat (2 ^ 118)) dFwd5 579 xs ys 0 579 := rfl

end
end FrontierFwd5CholQR1_S5
