/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Strict positive-definiteness of `tabM5 / denom5` via `2^174` integer Cholesky Gram repair. -/
import FrontierPriceGram5
import FrontierPriceTrialM5
import FrontierPriceLinNM5
import Frontier318RowSurplus
import Frontier318Symmetry
namespace FrontierPricePositivity5
open Frontier580Finite5 Frontier580ProductHelper FrontierPriceTrial5 FrontierPriceGram5
open Frontier318Finite (rationalTable toReal massList rowSurplus guards_of_tests)
open Frontier318Product (All)
open Frontier318Linear (row item)
open FortyBoxArray (read)
open BigOperators

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512


private def zipCons : List ℤ → List (List ℤ) → List (List ℤ)
  | x :: xs, y :: ys => (x :: y) :: zipCons xs ys
  | _, _ => []

private theorem zipCons_eq : ∀ (xs : List ℤ) (yss : List (List ℤ)),
    zipCons xs yss = List.zipWith List.cons xs yss
  | [], _ => by simp [zipCons]
  | _ :: _, [] => by simp [zipCons]
  | x :: xs, y :: ys => by simp [zipCons, zipCons_eq xs ys]

private def repNil : ℕ → List (List ℤ)
  | 0 => []
  | k + 1 => [] :: repNil k

private theorem repNil_eq : ∀ n : ℕ, repNil n = List.replicate n []
  | 0 => rfl
  | k + 1 => by simp [repNil, List.replicate_succ, repNil_eq k]

def fastTrans (n : ℕ) : List (List ℤ) → List (List ℤ)
  | [] => repNil n
  | r :: rs => zipCons r (fastTrans n rs)

theorem fastTrans_eq (n : ℕ) : ∀ rs : List (List ℤ),
    fastTrans n rs = transposeLH n rs
  | [] => by simp [fastTrans, transposeLH, repNil_eq]
  | r :: rs => by simp [fastTrans, transposeLH, zipCons_eq, fastTrans_eq n rs]

def mapToList : List (Array ℤ) → List (List ℤ)
  | [] => []
  | r :: rs => r.toList :: mapToList rs

theorem mapToList_eq : ∀ rs : List (Array ℤ),
    mapToList rs = rs.map Array.toList
  | [] => rfl
  | r :: rs => by simp [mapToList, mapToList_eq rs]


theorem all_of_lt5 {p : ℕ → Prop} : ∀ n, (∀ i < n, p i) → All p n
  | 0, _ => trivial
  | n + 1, h => ⟨all_of_lt5 n (fun i hi => h i (by omega)), h n (by omega)⟩

private def intLeB5 (x y : ℤ) : Bool :=
  match Int.sub y x with
  | .ofNat _ => true
  | .negSucc _ => false

private theorem intLeB5_eq {x y : ℤ} (h : intLeB5 x y = true) : x ≤ y := by
  unfold intLeB5 at h
  cases hsub : Int.sub y x with
  | ofNat n =>
    have : 0 ≤ y - x := by change 0 ≤ Int.sub y x; rw [hsub]; exact Int.natCast_nonneg n
    linarith
  | negSucc _ => rw [hsub] at h; cases h

private def intAbsFast5 : ℤ → ℤ
  | .ofNat n => .ofNat n
  | .negSucc n => .ofNat (Nat.succ n)

private theorem intAbsFast5_eq (x : ℤ) : intAbsFast5 x = |x| := by
  cases x with
  | ofNat n => simp [intAbsFast5]
  | negSucc n => rw [intAbsFast5, Int.abs_eq_natAbs]; rfl

private def massListFast5 (s d : ℤ) : ℕ → List ℤ → List ℤ → ℤ
  | 0, _, _ => .ofNat 0
  | k + 1, a :: as, b :: bs => Int.add (intAbsFast5 (Int.sub (Int.mul s a) (Int.mul d b))) (massListFast5 s d k as bs)
  | k + 1, [], b :: bs => Int.add (intAbsFast5 (Int.mul d b)) (massListFast5 s d k [] bs)
  | k + 1, a :: as, [] => Int.add (intAbsFast5 (Int.mul s a)) (massListFast5 s d k as [])
  | _ + 1, [], [] => .ofNat 0

private theorem massListFast5_eq (s d : ℤ) : ∀ (n : ℕ) (as bs : List ℤ),
    massListFast5 s d n as bs = massList s d n as bs
  | 0, _, _ => rfl
  | k + 1, a :: as, b :: bs => by
    change intAbsFast5 (s * a - d * b) + massListFast5 s d k as bs = _
    simp [massList, intAbsFast5_eq, massListFast5_eq s d k]
  | k + 1, [], b :: bs => by
    change intAbsFast5 (d * b) + massListFast5 s d k [] bs = _
    simp [massList, intAbsFast5_eq, massListFast5_eq s d k]
  | k + 1, a :: as, [] => by
    change intAbsFast5 (s * a) + massListFast5 s d k as [] = _
    simp [massList, intAbsFast5_eq, massListFast5_eq s d k]
  | _ + 1, [], [] => rfl

private def surplusRows5 (s d : ℤ) (n : ℕ) : ℕ → List (Array ℤ) → List (Array ℤ) → ℕ → Bool
  | _, _, _, 0 => true
  | i, ra :: ras, rg :: rgs, k + 1 =>
    let ma := ra.toList
    let mg := rg.toList
    intLeB5 (Int.add (.ofNat 1) (massListFast5 s d n ma mg))
      (Int.mul (.ofNat 2) (Int.sub (Int.mul s (ma[i]?.getD (.ofNat 0))) (Int.mul d (mg[i]?.getD (.ofNat 0))))) &&
      surplusRows5 s d n (Nat.succ i) ras rgs k
  | _, _, _, _ + 1 => false

theorem surplusRows5_sound (s d : ℤ) (n : ℕ) :
    ∀ (idx : ℕ) (as gs : List (Array ℤ)) (L k : ℕ),
      surplusRows5 s d n idx as gs L = true → k < L →
      1 + massList s d n (as.getD k #[]).toList (gs.getD k #[]).toList ≤
        2 * (s * item (as.getD k #[]) (idx + k) - d * item (gs.getD k #[]) (idx + k))
  | _, _, _, 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _, [], _, _ + 1, _, h, _ => by simp [surplusRows5] at h
  | _, _ :: _, [], _ + 1, _, h, _ => by simp [surplusRows5] at h
  | idx, ra :: _, rg :: _, _ + 1, 0, h, _ => by
    simp only [surplusRows5, Bool.and_eq_true] at h
    have hle := intLeB5_eq h.1
    rw [massListFast5_eq] at hle
    change 1 + _ ≤ 2 * (s * _ - d * _) at hle
    simpa [item, Array.getElem?_toList] using hle
  | idx, _ :: ras, _ :: rgs, L + 1, k + 1, h, hk => by
    simp only [surplusRows5, Bool.and_eq_true] at h
    have ih := surplusRows5_sound s d n (idx + 1) ras rgs L k h.2 (by omega)
    rw [show idx + 1 + k = idx + (k + 1) by omega] at ih
    simpa using ih

def checkGuardsFast5 (a g : FortyBoxArray.Rows) : Bool :=
  match forceIntH (Int.ofNat (2 ^ 174)), forceIntH denom5 with
  | .val s, .val d => surplusRows5 s d 580 0 a.toList g.toList 580
  | _, _ => false


theorem guardSliceJoin (s d : ℤ) (n idx a b : ℕ) (xs ys : List (Array ℤ))
    (hl : surplusRows5 s d n idx xs ys a = true)
    (hr : surplusRows5 s d n (idx+a) (xs.drop a) (ys.drop a) b = true) :
    surplusRows5 s d n idx xs ys (a+b) = true := by
  induction a generalizing idx xs ys with
  | zero => simpa only [Nat.zero_add, Nat.add_zero, List.drop_zero] using hr
  | succ a ih =>
    rcases xs with _ | ⟨x,xs⟩
    · simp [surplusRows5] at hl
    rcases ys with _ | ⟨y,ys⟩
    · simp [surplusRows5] at hl
    simp only [Nat.succ_add, surplusRows5, Bool.and_eq_true] at hl ⊢
    refine ⟨hl.1, ih (Nat.succ idx) xs ys hl.2 ?_⟩
    simpa only [Nat.succ_add, Nat.add_succ, List.drop_succ_cons] using hr

def guardBatch (s d : ℤ) (n : ℕ) (xs ys : FortyBoxArray.Rows) (start len : ℕ) : Bool :=
  match forceIntH s, forceIntH d with
  | .val s', .val d' => surplusRows5 s' d' n start (xs.toList.drop start) (ys.toList.drop start) len
  | _, _ => false

theorem guardBatchJoin (s d : ℤ) (n : ℕ) (xs ys : FortyBoxArray.Rows) (start a b : ℕ)
    (hl : guardBatch s d n xs ys start a = true)
    (hr : guardBatch s d n xs ys (start+a) b = true) :
    guardBatch s d n xs ys start (a+b) = true := by
  unfold guardBatch at hl hr ⊢
  rw [forceIntH_eq, forceIntH_eq] at hl hr ⊢
  apply guardSliceJoin s d n start a b _ _ hl
  simpa only [List.drop_drop] using hr

theorem fullGuardBatch (xs ys : FortyBoxArray.Rows) : checkGuardsFast5 xs ys = guardBatch (Int.ofNat (2 ^ 174)) denom5 580 xs ys 0 580 := rfl

end
end FrontierPricePositivity5
