/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   `O(N^2)` single-pass row verification of `tabY5 = 100 * (symY5Blocks + cutSTotInt) + scaleFwdToDen5 * (sSbaseFwd + benSTotInt + lStotFwd)`. -/
import FrontierPriceTrialY5
import FrontierFwd5DataTot
namespace FrontierPriceLinY5
open Frontier580Finite5 FrontierPriceTrial5 FrontierFwd5Data Frontier580ProductHelper
open Frontier318Linear (row item)
open FortyBoxArray (read)

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def combYRow : List ℤ → List ℤ → List ℤ → List ℤ → List ℤ → List ℤ
  | yb :: ybs, ct :: cts, ss :: sss, bs :: bss, ls :: lss =>
    Int.add (Int.mul (.ofNat 100) (Int.add yb ct)) (Int.mul scaleFwdToDen5 (Int.add (Int.add ss bs) ls)) :: combYRow ybs cts sss bss lss
  | _, _, _, _, _ => []

private theorem combYRow_getD :
    ∀ (l1 l2 l3 l4 l5 : List ℤ) (k : ℕ),
      k < l1.length → k < l2.length → k < l3.length → k < l4.length → k < l5.length →
      (combYRow l1 l2 l3 l4 l5).getD k 0 =
        100 * (l1.getD k 0 + l2.getD k 0) + scaleFwdToDen5 * (l3.getD k 0 + l4.getD k 0 + l5.getD k 0)
  | [], _, _, _, _, _, h1, _, _, _, _ => absurd h1 (by simp)
  | _ :: _, [], _, _, _, _, _, h2, _, _, _ => absurd h2 (by simp)
  | _ :: _, _ :: _, [], _, _, _, _, _, h3, _, _ => absurd h3 (by simp)
  | _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, h4, _ => absurd h4 (by simp)
  | _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, h5 => absurd h5 (by simp)
  | _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, 0, _, _, _, _, _ => by
    simp only [combYRow, List.getD_cons_zero]; rfl
  | _ :: l1, _ :: l2, _ :: l3, _ :: l4, _ :: l5, k + 1, h1, h2, h3, h4, h5 => by
    simp only [combYRow, List.getD_cons_succ]
    exact combYRow_getD l1 l2 l3 l4 l5 k
      (by simpa using h1) (by simpa using h2) (by simpa using h3) (by simpa using h4) (by simpa using h5)

private def checkYRows : List (Array ℤ) → List (Array ℤ) → List (Array ℤ) → List (Array ℤ) → List (Array ℤ) → List (Array ℤ) → ℕ → Bool
  | _, _, _, _, _, _, 0 => true
  | ry :: ys, ryb :: ybs, rct :: cts, rss :: sss, rbs :: bss, rls :: lss, k + 1 =>
    let l1 := ryb.toList; let l2 := rct.toList; let l3 := rss.toList; let l4 := rbs.toList; let l5 := rls.toList
    Nat.beq l1.length 580 && Nat.beq l2.length 580 && Nat.beq l3.length 580 &&
    Nat.beq l4.length 580 && Nat.beq l5.length 580 &&
    eqListIntH ry.toList (combYRow l1 l2 l3 l4 l5) &&
    checkYRows ys ybs cts sss bss lss k
  | _, _, _, _, _, _, _ + 1 => false

private theorem checkYRows_get :
    ∀ (ys ybs cts sss bss lss : List (Array ℤ)) (L k : ℕ),
      checkYRows ys ybs cts sss bss lss L = true → k < L →
      let l1 := ((ybs[k]?).getD #[]).toList
      let l2 := ((cts[k]?).getD #[]).toList
      let l3 := ((sss[k]?).getD #[]).toList
      let l4 := ((bss[k]?).getD #[]).toList
      let l5 := ((lss[k]?).getD #[]).toList
      l1.length = 580 ∧ l2.length = 580 ∧ l3.length = 580 ∧ l4.length = 580 ∧ l5.length = 580 ∧
      ((ys[k]?).getD #[]).toList = combYRow l1 l2 l3 l4 l5
  | _, _, _, _, _, _, 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | [], _, _, _, _, _, _ + 1, _, h, _ => by simp [checkYRows] at h
  | _ :: _, [], _, _, _, _, _ + 1, _, h, _ => by simp [checkYRows] at h
  | _ :: _, _ :: _, [], _, _, _, _ + 1, _, h, _ => by simp [checkYRows] at h
  | _ :: _, _ :: _, _ :: _, [], _, _, _ + 1, _, h, _ => by simp [checkYRows] at h
  | _ :: _, _ :: _, _ :: _, _ :: _, [], _, _ + 1, _, h, _ => by simp [checkYRows] at h
  | _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, [], _ + 1, _, h, _ => by simp [checkYRows] at h
  | _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, _ + 1, 0, h, _ => by
    simp only [checkYRows, Bool.and_eq_true, Nat.beq_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, heq⟩, _⟩
    exact ⟨h1, h2, h3, h4, h5, eqListIntH_eq heq⟩
  | _ :: ys, _ :: ybs, _ :: cts, _ :: sss, _ :: bss, _ :: lss, L + 1, k + 1, h, hk => by
    simp only [checkYRows, Bool.and_eq_true] at h
    exact checkYRows_get ys ybs cts sss bss lss L k h.2 (by omega)

private theorem tabY5_chk :
    checkYRows tabY5.toList symY5Blocks.toList cutSTotInt.toList sSbaseFwd.toList benSTotInt.toList lStotFwd.toList 580 = true := by
  decide +kernel

theorem tabY5_eq (i j : W4) :
    (read tabY5 : Matrix W4 W4 ℤ) i j =
      100 * ((read symY5Blocks : Matrix W4 W4 ℤ) i j + (read cutSTotInt : Matrix W4 W4 ℤ) i j) +
      scaleFwdToDen5 * ((read sSbaseFwd : Matrix W4 W4 ℤ) i j + (read benSTotInt : Matrix W4 W4 ℤ) i j + (read lStotFwd : Matrix W4 W4 ℤ) i j) := by
  obtain ⟨h1, h2, h3, h4, h5, heq⟩ :=
    checkYRows_get tabY5.toList symY5Blocks.toList cutSTotInt.toList sSbaseFwd.toList benSTotInt.toList lStotFwd.toList 580 i.val tabY5_chk i.isLt
  have hrow (m : FortyBoxArray.Rows) : (m.toList[i.val]?).getD #[] = row m i.val := by
    simp [row, Array.getElem?_toList]
  simp only [hrow] at h1 h2 h3 h4 h5 heq
  have hget (m : FortyBoxArray.Rows) : (read m : Matrix W4 W4 ℤ) i j = (row m i.val).toList.getD j.val 0 := by
    change item (row m i.val) j.val = _
    simp [item, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  simp only [hget]
  rw [heq, combYRow_getD _ _ _ _ _ j.val
    (by rw [h1]; exact j.isLt) (by rw [h2]; exact j.isLt) (by rw [h3]; exact j.isLt)
    (by rw [h4]; exact j.isLt) (by rw [h5]; exact j.isLt)]

#print axioms tabY5_eq
end
end FrontierPriceLinY5
