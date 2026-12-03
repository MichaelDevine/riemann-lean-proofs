/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Shared radix-`2^144` column-packing and entrywise L1 bound lemmas for `Block6` (`m < 6`). Apache-2.0. -/
import DistinctPriceBlock6
import Frontier580Blocks5
import Frontier580ProductHelper
namespace DistinctBankHelper
open Frontier580 Frontier580Finite5 Frontier580Structural Frontier580Character
open Frontier580ProductHelper FrontierPriceVB4 FrontierPricePPT4
open Frontier318Linear (row item)
open FortyBoxArray (read)
open BigOperators

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def AllPackOk6 (m : ℕ) (j : N4) : List (Block6 × Array ℤ) → Prop
  | [] => True
  | bc :: bcs =>
    (∀ w : IntBank4, packBank4 xField (iscatter6 m w bc.1) j = packBank4 xField w j + item bc.2 j.val) ∧
    AllPackOk6 m j bcs

theorem pack_foldl6 (m : ℕ) (j : N4) :
    ∀ (bcs : List (Block6 × Array ℤ)) (v : IntBank4),
      AllPackOk6 m j bcs →
      packBank4 xField ((bcs.map Prod.fst).foldl (iscatter6 m) v) j =
        packBank4 xField v j + ((bcs.map Prod.snd).map (fun c => item c j.val)).sum
  | [], v, _ => by simp
  | bc :: bcs, v, ⟨h1, hrest⟩ => by
    have ih := pack_foldl6 m j bcs (iscatter6 m v bc.1) hrest
    simp only [List.map_cons, List.foldl_cons, List.sum_cons]
    rw [ih, h1 v]
    abel

def sumColsAux6 : List (Array ℤ) → List ℤ
  | [] => List.replicate 580 0
  | c :: cs => List.zipWith (· + ·) c.toList (sumColsAux6 cs)

theorem sumColsAux6_len : ∀ cs : List (Array ℤ), (∀ c ∈ cs, c.size = 580) →
    (sumColsAux6 cs).length = 580
  | [], _ => by simp [sumColsAux6]
  | c :: cs, h => by
    have hc : c.size = 580 := h c (by simp)
    have ih := sumColsAux6_len cs (fun x hx => h x (by simp [hx]))
    simp [sumColsAux6, List.length_zipWith, ih, hc]

theorem sumColsAux6_getD : ∀ cs : List (Array ℤ), (∀ c ∈ cs, c.size = 580) → ∀ j < 580,
    (sumColsAux6 cs).getD j 0 = (cs.map (fun c => item c j)).sum
  | [], _, j, hj => by
    rw [sumColsAux6, List.map_nil, List.sum_nil, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp [hj]
  | c :: cs, h, j, hj => by
    have hc : c.size = 580 := h c (by simp)
    have hcs : ∀ x ∈ cs, x.size = 580 := fun x hx => h x (by simp [hx])
    have hl := sumColsAux6_len cs hcs
    have ih := sumColsAux6_getD cs hcs j hj
    have h1 : j < c.toList.length := by simp [hc, hj]
    have h2 : j < (sumColsAux6 cs).length := by omega
    have hz : (List.zipWith (· + ·) c.toList (sumColsAux6 cs)).getD j 0 =
        c.toList.getD j 0 + (sumColsAux6 cs).getD j 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
    simp only [sumColsAux6, List.map_cons, List.sum_cons]
    rw [hz, ih]; simp [item, List.getD_eq_getElem?_getD]

def checkYZSlice6 (bnd : ℕ) (xv : List ℤ) : List (Array ℤ) → List ℤ → ℕ → Bool
  | _, _, 0 => true
  | r :: rs, s :: ss, k + 1 =>
    let lr := r.toList
    (Nat.beq lr.length 580 && lr.all (fun v => Nat.ble v.natAbs bnd) && eqIntH (2 * s) (dotListH lr xv)) &&
      checkYZSlice6 bnd xv rs ss k
  | _, _, _ + 1 => false

theorem checkYZSlice6_spec (bnd : ℕ) (xv : List ℤ) :
    ∀ (rs : List (Array ℤ)) (ss : List ℤ) (L k : ℕ),
      checkYZSlice6 bnd xv rs ss L = true → k < L →
      let lr := ((rs[k]?).getD #[]).toList
      lr.length = 580 ∧ (∀ i < 580, |(lr[i]?).getD 0| ≤ (bnd : ℤ)) ∧ 2 * (ss.getD k 0) = dotListH lr xv
  | _, _, 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | [], _, _ + 1, _, h, _ => by simp [checkYZSlice6] at h
  | _ :: _, [], _ + 1, _, h, _ => by simp [checkYZSlice6] at h
  | r :: _, s :: _, _ + 1, 0, h, _ => by
    simp only [checkYZSlice6, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, Nat.ble_eq] at h
    refine ⟨h.1.1.1, fun i hi => ?_, eqIntH_eq h.1.2⟩
    have hi' : i < r.toList.length := h.1.1.1 ▸ hi
    simp only [List.getElem?_cons_zero, Option.getD_some, List.getElem?_eq_getElem hi']
    rw [Int.abs_eq_natAbs]; exact_mod_cast h.1.1.2 r.toList[i] (List.getElem_mem hi')
  | _ :: rs, _ :: ss, L + 1, k + 1, h, hk => by
    simp only [checkYZSlice6, Bool.and_eq_true] at h
    simpa [List.getD_cons_succ] using checkYZSlice6_spec bnd xv rs ss L k h.2 (by omega)

def strictIntList6 : List ℤ → StrictH (List ℤ)
  | [] => .val []
  | x :: xs =>
    match forceIntH x, strictIntList6 xs with
    | .val x', .val xs' => .val (x' :: xs')
    | _, _ => .dummy

theorem strictIntList6_eq : ∀ xs : List ℤ, strictIntList6 xs = .val xs
  | [] => rfl
  | x :: xs => by simp [strictIntList6, forceIntH_eq, strictIntList6_eq xs]

def runYZBatchAux6 (bnd : ℕ) (xv sc : List ℤ) (rs : List (Array ℤ)) (slice : ℕ) : Bool :=
  match forceNatH bnd, strictIntList6 xv, strictIntList6 sc with
  | .val bnd', .val xv', .val sc' => checkYZSlice6 bnd' xv' rs sc' slice
  | _, _, _ => false

theorem runYZBatchAux6_eq (bnd : ℕ) (xv sc : List ℤ) (rs : List (Array ℤ)) (slice : ℕ) :
    runYZBatchAux6 bnd xv sc rs slice = checkYZSlice6 bnd xv rs sc slice := by
  unfold runYZBatchAux6
  rw [forceNatH_eq, strictIntList6_eq, strictIntList6_eq]

theorem rangeAbsSum_fast6 (r : Array ℤ) : ∀ cols : ℕ,
    ((List.range cols).map (fun p => |(r[p]?.getD 0)|)).sum = ((r.toList.take cols).map (fun v => |v|)).sum
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, rangeAbsSum_fast6 r n, List.take_add_one,
      List.map_append, List.sum_append]
    congr 1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [← Array.getElem?_toList]
    cases r.toList[n]? <;> simp

def fastL1Sq6 (u : Rows) (cols : ℕ) : ℤ :=
  (u.toList.map (fun r => (((r.toList.take cols).map (fun v => |v|)).sum) ^ 2)).sum

theorem rowL1Sq_fast6 (u : Rows) (cols : ℕ) : rowL1Sq u cols = fastL1Sq6 u cols := by
  simp only [rowL1Sq, fastL1Sq6, rangeAbsSum_fast6]

def blockBound6 : Block6 → ℤ
  | .b5 (.std ⟨.lf4 s, u⟩) => rowL1Sq u (lfColumns4 s).length * (2 ^ 56)
  | .b5 (.std ⟨.cut4 s, u⟩) => rowL1Sq u (cut4Columns s).length * (2 ^ 49)
  | .b5 (.ppt B u) => rowL1Sq u (pptColumns B).length * (2 ^ 56)
  | .ppt21 B u => rowL1Sq u (ppt21Columns B).length * (2 ^ 56)
  | .ppt12 B u => rowL1Sq u (ppt12Columns B).length * (2 ^ 56)

def fastBlockBound6 : Block6 → ℤ
  | .b5 (.std ⟨.lf4 s, u⟩) => fastL1Sq6 u (lfColumns4 s).length * (2 ^ 56)
  | .b5 (.std ⟨.cut4 s, u⟩) => fastL1Sq6 u (cut4Columns s).length * (2 ^ 49)
  | .b5 (.ppt B u) => fastL1Sq6 u (pptColumns B).length * (2 ^ 56)
  | .ppt21 B u => fastL1Sq6 u (ppt21Columns B).length * (2 ^ 56)
  | .ppt12 B u => fastL1Sq6 u (ppt12Columns B).length * (2 ^ 56)

theorem blockBound6_eq_fast (b : Block6) : blockBound6 b = fastBlockBound6 b := by
  cases b with
  | ppt21 B u => simp [blockBound6, fastBlockBound6, rowL1Sq_fast6]
  | ppt12 B u => simp [blockBound6, fastBlockBound6, rowL1Sq_fast6]
  | b5 b5 =>
    cases b5 with
    | ppt B u => simp [blockBound6, fastBlockBound6, rowL1Sq_fast6]
    | std b4 =>
      rcases b4 with ⟨sh, u⟩
      cases sh <;> simp [blockBound6, fastBlockBound6, rowL1Sq_fast6]

theorem packT_eq6 (v : IntBank4) (M : Matrix N4 N4 ℤ)
    (hsym : ∀ i j, icell4 v j i = icell4 v i j)
    (hbndV : ∀ i j, |symInt4 v i j| ≤ 2 ^ 141)
    (hbndM : ∀ i j, |M i j| ≤ 2 ^ 141)
    (hpack : ∀ j : N4, 2 * packBank4 xField v j =
      ∑ i : N4, M j i * mon xField (FrontierWords.indexedWord4 i)) :
    M = symInt4 v := by
  have hT := eq_of_pack_eq v (FortyBoxArray.tab M.transpose) hsym hbndV
    (fun i j => by rw [FortyBoxArray.read_tab]; exact hbndM j i)
    (fun j => by rw [FortyBoxArray.read_tab]; exact hpack j)
  rw [FortyBoxArray.read_tab] at hT
  have h2 := congrArg Matrix.transpose hT
  rw [Matrix.transpose_transpose] at h2
  rw [h2]
  apply Matrix.ext; intro i j
  change symInt4 v j i = symInt4 v i j
  simp only [symInt4]
  ring

theorem icell4_abs_step6 (m : ℕ) (hm : m < 6) (b : Block6) (v : IntBank4) (i j : N4) :
    |icell4 (iscatter6 m v b) i j| ≤ |icell4 v i j| + blockBound6 b := by
  cases b with
  | ppt21 B u => exact icell4_abs_ppt21 m hm B u v i j
  | ppt12 B u => exact icell4_abs_ppt12 m hm B u v i j
  | b5 b5 =>
    cases b5 with
    | ppt B u => exact icell4_abs_ppt6 m hm B u v i j
    | std b4 =>
      rcases b4 with ⟨sh, u⟩
      cases sh with
      | lf4 s => exact icell4_abs_lf6 m hm s u v i j
      | cut4 s => exact icell4_abs_cut m s u v i j

theorem icell4_abs_foldl6 (m : ℕ) (hm : m < 6) :
    ∀ (bs : List Block6) (v : IntBank4) (acc : ℤ) (i j : N4),
      |icell4 v i j| ≤ acc →
      |icell4 (bs.foldl (iscatter6 m) v) i j| ≤ bs.foldl (fun a b => a + blockBound6 b) acc
  | [], _, _, _, _, h => h
  | b :: bs, v, acc, i, j, h =>
    icell4_abs_foldl6 m hm bs (iscatter6 m v b) (acc + blockBound6 b) i j
      ((icell4_abs_step6 m hm b v i j).trans (add_le_add_left h (blockBound6 b)))

theorem two_mul_le6 {a b c : ℤ} (h1 : a ≤ b) (h2 : 2 * b ≤ c) : 2 * a ≤ c := by omega

theorem getD_drop_zero6 {α : Type} (l : List α) (a k : ℕ) (d : α) :
    (l.drop a).getD k d = l.getD (a + k) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

end
end DistinctBankHelper
