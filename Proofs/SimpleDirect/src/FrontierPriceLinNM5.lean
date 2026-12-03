/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   `O(N^2)` single-pass row verification of `tabN5 = denom5 * E0 + tabZ5 + tabP5`,
   `tabM5 = tabN5 - tabY5`, and symmetry of `tabN5` and `tabM5`. -/
import FrontierPriceTrialY5
import FrontierPriceTrialZ5
import FrontierPriceTrialRP5
import FrontierPriceTrialN5
import FrontierPriceTrialM5
namespace FrontierPriceLinNM5
open Frontier580Finite5 FrontierPriceTrial5 Frontier580ProductHelper
open Frontier318Linear (row item)
open FortyBoxArray (read)

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def combNRow (i : ℕ) : ℕ → List ℤ → List ℤ → List ℤ
  | j, z :: zs, p :: ps =>
    Int.add (Int.add (if Nat.beq i 0 && Nat.beq j 0 then denom5 else .ofNat 0) z) p :: combNRow i (Nat.succ j) zs ps
  | _, _, _ => []

private theorem combNRow_getD (i : ℕ) :
    ∀ (l1 l2 : List ℤ) (j k : ℕ),
      k < l1.length → k < l2.length →
      (combNRow i j l1 l2).getD k 0 = (if i = 0 ∧ j + k = 0 then denom5 else 0) + l1.getD k 0 + l2.getD k 0
  | [], _, _, _, h1, _ => absurd h1 (by simp)
  | _ :: _, [], _, _, _, h2 => absurd h2 (by simp)
  | _ :: _, _ :: _, j, 0, _, _ => by
    have hb : (Nat.beq i 0 && Nat.beq j 0) = true ↔ (i = 0 ∧ j = 0) := by
      simp [Bool.and_eq_true, Nat.beq_eq]
    simp only [combNRow, List.getD_cons_zero, Nat.add_zero]
    change (if (Nat.beq i 0 && Nat.beq j 0) = true then denom5 else 0) + _ + _ = _
    simp only [hb]
  | _ :: l1, _ :: l2, j, k + 1, h1, h2 => by
    simp only [combNRow, List.getD_cons_succ, combNRow_getD i l1 l2 (j + 1) k (by simpa using h1) (by simpa using h2)]
    rw [show j + 1 + k = j + (k + 1) by omega]

private def checkNMRows : ℕ → List (Array ℤ) → List (Array ℤ) → List (Array ℤ) → List (Array ℤ) → List (Array ℤ) → ℕ → Bool
  | _, _, _, _, _, _, 0 => true
  | i, rn :: ns, rm :: ms, rz :: zs, rp :: ps, ry :: ys, k + 1 =>
    let ln := rn.toList; let lz := rz.toList; let lp := rp.toList; let ly := ry.toList
    Nat.beq ln.length 580 && Nat.beq lz.length 580 && Nat.beq lp.length 580 && Nat.beq ly.length 580 &&
    eqListIntH ln (combNRow i 0 lz lp) &&
    eqListIntH rm.toList (List.zipWith Int.sub ln ly) &&
    checkNMRows (Nat.succ i) ns ms zs ps ys k
  | _, _, _, _, _, _, _ + 1 => false

private theorem checkNMRows_get :
    ∀ (i0 : ℕ) (ns ms zs ps ys : List (Array ℤ)) (L k : ℕ),
      checkNMRows i0 ns ms zs ps ys L = true → k < L →
      let ln := ((ns[k]?).getD #[]).toList
      let lz := ((zs[k]?).getD #[]).toList
      let lp := ((ps[k]?).getD #[]).toList
      let ly := ((ys[k]?).getD #[]).toList
      ln.length = 580 ∧ lz.length = 580 ∧ lp.length = 580 ∧ ly.length = 580 ∧
      ln = combNRow (i0 + k) 0 lz lp ∧
      ((ms[k]?).getD #[]).toList = List.zipWith (· - ·) ln ly
  | _, _, _, _, _, _, 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _, [], _, _, _, _, _ + 1, _, h, _ => by simp [checkNMRows] at h
  | _, _ :: _, [], _, _, _, _ + 1, _, h, _ => by simp [checkNMRows] at h
  | _, _ :: _, _ :: _, [], _, _, _ + 1, _, h, _ => by simp [checkNMRows] at h
  | _, _ :: _, _ :: _, _ :: _, [], _, _ + 1, _, h, _ => by simp [checkNMRows] at h
  | _, _ :: _, _ :: _, _ :: _, _ :: _, [], _ + 1, _, h, _ => by simp [checkNMRows] at h
  | i0, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, _ + 1, 0, h, _ => by
    simp only [checkNMRows, Bool.and_eq_true, Nat.beq_eq, Nat.add_zero] at h ⊢
    rcases h with ⟨⟨⟨⟨⟨⟨hn, hz⟩, hp⟩, hy⟩, heqn⟩, heqm⟩, _⟩
    exact ⟨hn, hz, hp, hy, eqListIntH_eq heqn, eqListIntH_eq heqm⟩
  | i0, _ :: ns, _ :: ms, _ :: zs, _ :: ps, _ :: ys, L + 1, k + 1, h, hk => by
    simp only [checkNMRows, Bool.and_eq_true] at h
    have ih := checkNMRows_get (i0 + 1) ns ms zs ps ys L k h.2 (by omega)
    simpa [show i0 + 1 + k = i0 + (k + 1) by omega] using ih

private theorem nm_chk :
    checkNMRows 0 tabN5.toList tabM5.toList tabZ5.toList tabP5.toList tabY5.toList 580 = true := by
  decide +kernel

private theorem nSymB5 :
    eqMatIntH (tabN5.toList.map Array.toList) (transposeLH 580 (tabN5.toList.map Array.toList)) = true := by
  decide +kernel
private theorem mSymB5 :
    eqMatIntH (tabM5.toList.map Array.toList) (transposeLH 580 (tabM5.toList.map Array.toList)) = true := by
  decide +kernel
private theorem mRect5 : tabM5.toList.all (fun r => Nat.beq r.toList.length 580) = true := by decide +kernel
private theorem nRect5 : tabN5.toList.all (fun r => Nat.beq r.toList.length 580) = true := by decide +kernel

theorem tabN5_eq (i j : W4) :
    (read tabN5 : Matrix W4 W4 ℤ) i j =
      (if i = 0 ∧ j = 0 then denom5 else 0) + (read tabZ5 : Matrix W4 W4 ℤ) i j + (read tabP5 : Matrix W4 W4 ℤ) i j := by
  obtain ⟨_, hz, hp, _, heqn, _⟩ :=
    checkNMRows_get 0 tabN5.toList tabM5.toList tabZ5.toList tabP5.toList tabY5.toList 580 i.val nm_chk i.isLt
  simp only [Nat.zero_add] at heqn
  have hrow (m : FortyBoxArray.Rows) : (m.toList[i.val]?).getD #[] = row m i.val := by
    simp [row, Array.getElem?_toList]
  simp only [hrow] at hz hp heqn
  have hget (m : FortyBoxArray.Rows) : (read m : Matrix W4 W4 ℤ) i j = (row m i.val).toList.getD j.val 0 := by
    change item (row m i.val) j.val = _
    simp [item, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  simp only [hget]
  rw [heqn, combNRow_getD i.val _ _ 0 j.val (by rw [hz]; exact j.isLt) (by rw [hp]; exact j.isLt), Nat.zero_add]
  have hi0 : (i.val = 0) ↔ (i = 0) := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  have hj0 : (j.val = 0) ↔ (j = 0) := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  simp only [hi0, hj0]

theorem tabM5_eq (i j : W4) :
    (read tabM5 : Matrix W4 W4 ℤ) i j = (read tabN5 : Matrix W4 W4 ℤ) i j - (read tabY5 : Matrix W4 W4 ℤ) i j := by
  obtain ⟨hn, _, _, hy, _, heqm⟩ :=
    checkNMRows_get 0 tabN5.toList tabM5.toList tabZ5.toList tabP5.toList tabY5.toList 580 i.val nm_chk i.isLt
  have hrow (m : FortyBoxArray.Rows) : (m.toList[i.val]?).getD #[] = row m i.val := by
    simp [row, Array.getElem?_toList]
  simp only [hrow] at hn hy heqm
  have hget (m : FortyBoxArray.Rows) : (read m : Matrix W4 W4 ℤ) i j = (row m i.val).toList.getD j.val 0 := by
    change item (row m i.val) j.val = _
    simp [item, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  simp only [hget]
  rw [heqm]
  simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith,
    List.getElem?_eq_getElem (by rw [hn]; exact j.isLt : j.val < (row tabN5 i.val).toList.length),
    List.getElem?_eq_getElem (by rw [hy]; exact j.isLt : j.val < (row tabY5 i.val).toList.length)]

theorem tabN5_sym : (read tabN5 : Matrix W4 W4 ℤ).transpose = read tabN5 := by
  have hr : ∀ r ∈ tabN5.toList, r.size = 580 := fun r hr => by simpa using List.all_eq_true.mp nRect5 r hr
  exact (read_transpose_of_listsH tabN5 tabN5 580 580 hr (eqMatIntH_eq nSymB5)).symm

theorem tabM5_sym : (read tabM5 : Matrix W4 W4 ℤ).transpose = read tabM5 := by
  have hr : ∀ r ∈ tabM5.toList, r.size = 580 := fun r hr => by simpa using List.all_eq_true.mp mRect5 r hr
  exact (read_transpose_of_listsH tabM5 tabM5 580 580 hr (eqMatIntH_eq mSymB5)).symm

#print axioms tabN5_eq
#print axioms tabM5_eq
#print axioms tabN5_sym
#print axioms tabM5_sym
end
end FrontierPriceLinNM5
