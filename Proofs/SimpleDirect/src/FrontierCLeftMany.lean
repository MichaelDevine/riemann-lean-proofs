/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCLeftAssemble
namespace FrontierCLeftMany
open FrontierMixedTable FrontierCubature FrontierSplitPrice Frontier318Linear
open Frontier318Product FrontierCLeftAssemble
set_option maxRecDepth 100000

def addVec : List ℤ → List ℤ → List ℤ
  | x :: xs, y :: ys => (x + y) :: addVec xs ys
  | _, _ => []

theorem replicate_zero_cast (js : List ℕ) :
    (List.replicate js.length (0 : ℤ)).map (fun z : ℤ => (z : ℚ)) = js.map (fun _ => (0 : ℚ)) := by
  induction js with
  | nil => rfl
  | cons _ js ih => simp [List.replicate_succ, ih]

theorem addVec_cast (js : List ℕ) :
    ∀ (u v : List ℤ) (g1 g2 : ℕ → ℚ),
      u.map (fun z : ℤ => (z : ℚ)) = js.map g1 →
      v.map (fun z : ℤ => (z : ℚ)) = js.map g2 →
      (addVec u v).map (fun z : ℤ => (z : ℚ)) = js.map (fun j => g1 j + g2 j) := by
  induction js with
  | nil =>
    intro u _ _ _ hu _
    cases u <;> simp at hu
    rfl
  | cons j js ih =>
    intro u v g1 g2 hu hv
    cases u with
    | nil => simp at hu
    | cons a u =>
      cases v with
      | nil => simp at hv
      | cons b v =>
        simp only [List.map_cons, List.cons.injEq] at hu hv
        simp only [addVec, List.map_cons, Int.cast_add, hu.1, hv.1,
          ih u v g1 g2 hu.2 hv.2]

def sumVecs (len : ℕ) : List (Bool × List ℤ) → Bool × List ℤ
  | [] => (true, List.replicate len 0)
  | r :: rs =>
    let tail := sumVecs len rs
    (r.1 && tail.1, addVec r.2 tail.2)

theorem sumVecs_spec {α : Type} (js : List ℕ) (xs : List α)
    (f : α → Bool × List ℤ) (fq : α → ℕ → ℚ)
    (hf : ∀ a ∈ xs, (f a).1 = true →
      (f a).2.map (fun z : ℤ => (z : ℚ)) = js.map (fun j => (tden : ℚ) * fq a j))
    (hok : (sumVecs js.length (xs.map f)).1 = true) :
    (sumVecs js.length (xs.map f)).2.map (fun z : ℤ => (z : ℚ)) =
      js.map (fun j => (tden : ℚ) * (xs.map fun a => fq a j).sum) := by
  induction xs with
  | nil =>
    simpa [sumVecs] using replicate_zero_cast js
  | cons a xs ih =>
    simp only [List.map_cons, sumVecs, Bool.and_eq_true] at hok ⊢
    have h1 := hf a (by simp) hok.1
    have h2 := ih (fun b hb => hf b (by simp [hb])) hok.2
    rw [addVec_cast js _ _ _ _ h1 h2]
    apply List.map_congr_left
    intro j _
    simp only [List.map_cons, List.sum_cons]
    ring

def sharedMany (M : List WP → List ℕ → Bool × List ℤ) (w : List ℕ)
    (ms : List ℕ) (js : List ℕ) : Bool × List ℤ :=
  let v := w.map fun c => (c, 0)
  let n := js.length
  match ms with
  | [] => M v js
  | [a] => sumVecs n ((List.range w.length).map fun i => M (bumpAt v i (a + 1)) js)
  | [a, b] => sumVecs n ((List.range w.length).map fun i =>
      sumVecs n ((List.range w.length).map fun k =>
        if i = k then (true, List.replicate n 0)
        else M (bumpAt (bumpAt v i (a + 1)) k (b + 1)) js))
  | _ => (true, List.replicate n 0)

theorem sharedMany_spec (M : List WP → List ℕ → Bool × List ℤ) (T_q : List WP → ℕ → ℚ)
    (hM : ∀ p js, (M p js).1 = true →
      (M p js).2.map (fun z : ℤ => (z : ℚ)) = js.map (fun j => (tden : ℚ) * T_q p j))
    (w : List ℕ) (ms : List ℕ) (js : List ℕ) (hok : (sharedMany M w ms js).1 = true) :
    (sharedMany M w ms js).2.map (fun z : ℤ => (z : ℚ)) =
      js.map (fun j => (tden : ℚ) * sharedOf T_q w j ms) := by
  unfold sharedMany at hok
  unfold sharedMany sharedOf
  match ms with
  | [] => exact hM _ js hok
  | [a] => exact sumVecs_spec js _ _ _ (fun i _ hi => hM _ js hi) hok
  | [a, b] =>
    refine sumVecs_spec js _ _ _ (fun i _ hi => ?_) hok
    refine sumVecs_spec js _ _ _ (fun k _ hk => ?_) hi
    by_cases hik : i = k
    · simpa [hik] using replicate_zero_cast js
    · simp only [hik, ite_false] at hk ⊢
      exact hM _ js hk
  | _ :: _ :: _ :: _ => simpa using replicate_zero_cast js

def encodeGroup (g : List ℕ × List ℕ) : Array ℤ :=
  (((g.1.length : ℤ) :: g.1.map Int.ofNat) ++ g.2.map Int.ofNat).toArray

def decodeGroup (a : Array ℤ) : List ℕ × List ℕ :=
  match a.toList with
  | [] => ([], [])
  | mlen :: rest =>
    let m := mlen.toNat
    ((rest.take m).map Int.toNat, (rest.drop m).map Int.toNat)

private def allMarksDef : List (List ℕ) :=
  ((FrontierDetectors.rows.toList.flatMap fun r =>
    (rowSlots r.1 r.2).toList.map Prod.snd)).eraseDups

private def groupJsDef (ms : List ℕ) : List ℕ :=
  ((FrontierDetectors.rows.toList.flatMap fun r =>
    ((rowSlots r.1 r.2).toList.filter fun km => km.2 = ms).map Prod.fst)).eraseDups

private def groupsDef : Rows :=
  (allMarksDef.map fun ms => encodeGroup (ms, groupJsDef ms)).toArray

frontier_trial groupsLit := groupsDef

def flatSlots : List (ℕ × List ℕ) :=
  (groupsLit.toList.map decodeGroup).flatMap fun g => g.2.map fun j => (j, g.1)

private def slotIdxManyDef : Rows := Array.ofFn fun i : Fin 146 =>
  let r := FrontierDetectors.row i
  (rowSlots r.1 r.2).map fun km => (flatSlots.idxOf km : ℤ)

frontier_trial slotIdxManyLit := slotIdxManyDef

def cellManyMetaOk (i t : ℕ) : Bool :=
  let r := (FrontierDetectors.rows[i]?).getD ([], 1)
  let idx := (item (row slotIdxManyLit i) t).toNat
  decide (idx < flatSlots.length ∧
    (flatSlots[idx]?).getD (1, []) = ((rowSlots r.1 r.2)[t]?).getD (1, []))

def checkRowManyMeta (i : ℕ) : Bool :=
  decide ((row wLit i).size = 7 ∧ (row slotIdxManyLit i).size = 7) &&
  (List.range 7).all (cellManyMetaOk i)

set_option maxHeartbeats 0 in
frontier_rows metaManyRowsOk 146 checkRowManyMeta

theorem wLit_size : wLit.size = 146 := by decide +kernel
theorem slotIdxMany_size : slotIdxManyLit.size = 146 := by decide +kernel

def evalGroups (M : List WP → List ℕ → Bool × List ℤ) (w : List ℕ) :
    List (List ℕ × List ℕ) → Bool × List ℤ
  | [] => (true, [])
  | (ms, js) :: gs =>
    let r := sharedMany M w ms js
    let tail := evalGroups M w gs
    (r.1 && tail.1, r.2 ++ tail.2)

theorem evalGroups_spec (M : List WP → List ℕ → Bool × List ℤ) (T_q : List WP → ℕ → ℚ)
    (hM : ∀ p js, (M p js).1 = true →
      (M p js).2.map (fun z : ℤ => (z : ℚ)) = js.map (fun j => (tden : ℚ) * T_q p j))
    (w : List ℕ) (gs : List (List ℕ × List ℕ))
    (hok : (evalGroups M w gs).1 = true) :
    (evalGroups M w gs).2.map (fun z : ℤ => (z : ℚ)) =
      (gs.flatMap fun g => g.2.map fun j => (j, g.1)).map
        (fun km => (tden : ℚ) * sharedOf T_q w km.1 km.2) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rcases g with ⟨ms, js⟩
    simp only [evalGroups, Bool.and_eq_true] at hok ⊢
    rw [List.map_append, List.flatMap_cons, List.map_append, List.map_map,
      sharedMany_spec M T_q hM w ms js hok.1, ih hok.2]
    rfl

def assembleRowsList (sh : Array ℤ) : List (Array ℤ) → List (Array ℤ) → List ℤ
  | rw :: rws, si :: sis =>
    let g (t : ℕ) : ℤ := (sh[(item si t).toNat]?).getD 0
    (item rw 0 * g 0) ::
    (item rw 1 * g 1 + item rw 2 * g 2 + item rw 3 * g 3) ::
    (item rw 4 * g 4 + item rw 5 * g 5 + item rw 6 * g 6) ::
    assembleRowsList sh rws sis
  | _, _ => []

theorem assembleRowsList_length (sh : Array ℤ) :
    ∀ (rws sis : List (Array ℤ)), rws.length = sis.length →
      (assembleRowsList sh rws sis).length = 3 * rws.length
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | _ :: rws, _ :: sis, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp only [assembleRowsList, List.length_cons, assembleRowsList_length sh rws sis h]
    omega

theorem assembleRowsList_get (sh : Array ℤ) :
    ∀ (rws sis : List (Array ℤ)) (i : ℕ), i < rws.length → rws.length = sis.length →
      let rw := (rws[i]?).getD #[]
      let si := (sis[i]?).getD #[]
      let g (t : ℕ) : ℤ := (sh[(item si t).toNat]?).getD 0
      let out := assembleRowsList sh rws sis
      (out[3 * i]?).getD 0 = item rw 0 * g 0 ∧
      (out[3 * i + 1]?).getD 0 = item rw 1 * g 1 + item rw 2 * g 2 + item rw 3 * g 3 ∧
      (out[3 * i + 2]?).getD 0 = item rw 4 * g 4 + item rw 5 * g 5 + item rw 6 * g 6
  | [], _, i, hi, _ => by simp at hi
  | _ :: _, [], _, _, hlen => by simp at hlen
  | rw :: rws, si :: sis, 0, _, _ => by
    simp [assembleRowsList]
  | rw :: rws, si :: sis, i + 1, hi, hlen => by
    simp only [List.length_cons, Nat.add_lt_add_iff_right, Nat.succ.injEq] at hi hlen
    have ih := assembleRowsList_get sh rws sis i hi hlen
    have e0 : 3 * (i + 1) = (3 * i) + 3 := by omega
    have e1 : 3 * (i + 1) + 1 = (3 * i + 1) + 3 := by omega
    have e2 : 3 * (i + 1) + 2 = (3 * i + 2) + 3 := by omega
    simpa only [assembleRowsList, List.getElem?_cons_succ, e0, e1, e2] using ih

def assembleWordMany (M : List WP → List ℕ → Bool × List ℤ) (w : List ℕ) : Bool × List ℤ :=
  let res := evalGroups M w (groupsLit.toList.map decodeGroup)
  let sh := res.2.toArray
  (res.1, assembleRowsList sh wLit.toList slotIdxManyLit.toList)

theorem assembleWordMany_length (M : List WP → List ℕ → Bool × List ℤ) (w : List ℕ) :
    (assembleWordMany M w).2.length = 438 := by
  unfold assembleWordMany
  rw [assembleRowsList_length]
  · simp [wLit_size]
  · simp [wLit_size, slotIdxMany_size]

private theorem term_many_spec (M : List WP → List ℕ → Bool × List ℤ) (T_q : List WP → ℕ → ℚ)
    (hM : ∀ p js, (M p js).1 = true →
      (M p js).2.map (fun z : ℤ => (z : ℚ)) = js.map (fun j => (tden : ℚ) * T_q p j))
    (w : List ℕ) (hok : (evalGroups M w (groupsLit.toList.map decodeGroup)).1 = true)
    (i : Fin 146) (t : ℕ) (ht : t < 7) :
    let sh := (evalGroups M w (groupsLit.toList.map decodeGroup)).2.toArray
    let r := FrontierDetectors.row i
    let idx := (item (row slotIdxManyLit i.val) t).toNat
    ((item (row wLit i.val) t * (sh[idx]?).getD 0 : ℤ) : ℚ) =
      (lden : ℚ) * (((rowWeightsQ r.1 r.2)[t]?).getD 0 *
        sharedOf T_q w ((rowSlots r.1 r.2)[t]?.getD (1, [])).1 ((rowSlots r.1 r.2)[t]?.getD (1, [])).2) := by
  have hm0 := all_get metaManyRowsOk i.isLt
  simp only [checkRowManyMeta, Bool.and_eq_true] at hm0
  have hm1 := of_decide_eq_true (List.all_eq_true.mp hm0.2 t (List.mem_range.mpr ht))
  have sz : i.val < FrontierDetectors.rows.size := i.isLt
  have hr : (FrontierDetectors.rows[i.val]?).getD ([], 1) = FrontierDetectors.row i := by
    simp [FrontierDetectors.row, Array.getElem?_eq_getElem sz]
  simp only [cellManyMetaOk, decide_eq_true_eq, hr] at hm1
  obtain ⟨hidx, hslot⟩ := hm1
  obtain ⟨_, _, hw⟩ := cellMeta_spec i t ht
  have heg := evalGroups_spec M T_q hM w (groupsLit.toList.map decodeGroup) hok
  set shL := (evalGroups M w (groupsLit.toList.map decodeGroup)).2
  set idx := (item (row slotIdxManyLit i.val) t).toNat
  have hlen : shL.length = flatSlots.length := by
    have := congrArg List.length heg
    simpa [flatSlots] using this
  have hidx_sh : idx < shL.length := hlen.symm ▸ hidx
  have hget := congrArg (fun l : List ℚ => l[idx]?) heg
  change (shL.map (fun z : ℤ => (z : ℚ)))[idx]? = (flatSlots.map _)[idx]? at hget
  simp only [List.getElem?_map, List.getElem?_eq_getElem hidx_sh, List.getElem?_eq_getElem hidx,
    Option.map_some] at hget
  have hval : ((shL.toArray[idx]?).getD 0 : ℚ) =
      (tden : ℚ) * sharedOf T_q w ((flatSlots[idx]?).getD (1, [])).1 ((flatSlots[idx]?).getD (1, [])).2 := by
    have ha : idx < shL.toArray.size := by simpa using hidx_sh
    simpa [Array.getElem?_eq_getElem ha, List.getElem?_eq_getElem hidx] using Option.some.inj hget
  dsimp only
  rw [Int.cast_mul, hw, hval, hslot, lden_eq, Int.cast_mul]
  ring

theorem assembleWordMany_spec (M : List WP → List ℕ → Bool × List ℤ) (T_q : List WP → ℕ → ℚ)
    (hM : ∀ p js, (M p js).1 = true →
      (M p js).2.map (fun z : ℤ => (z : ℚ)) = js.map (fun j => (tden : ℚ) * T_q p j))
    (w : List ℕ) (hok : (assembleWordMany M w).1 = true) (i : Fin 146) :
    let vals := (assembleWordMany M w).2
    let q := rawLeft T_q (FrontierDetectors.row i) w
    (((vals[3 * i.val]?).getD 0 : ℚ) = (lden : ℚ) * q.1) ∧
    (((vals[3 * i.val + 1]?).getD 0 : ℚ) = (lden : ℚ) * q.2.1) ∧
    (((vals[3 * i.val + 2]?).getD 0 : ℚ) = (lden : ℚ) * q.2.2) := by
  have hok' : (evalGroups M w (groupsLit.toList.map decodeGroup)).1 = true := hok
  have t0 := term_many_spec M T_q hM w hok' i 0 (by decide)
  have t1 := term_many_spec M T_q hM w hok' i 1 (by decide)
  have t2 := term_many_spec M T_q hM w hok' i 2 (by decide)
  have t3 := term_many_spec M T_q hM w hok' i 3 (by decide)
  have t4 := term_many_spec M T_q hM w hok' i 4 (by decide)
  have t5 := term_many_spec M T_q hM w hok' i 5 (by decide)
  have t6 := term_many_spec M T_q hM w hok' i 6 (by decide)
  have hrw := rowWeights_leftOf (sharedOf T_q w) (FrontierDetectors.row i).1 (FrontierDetectors.row i).2
  have rw0 := congrArg Prod.fst hrw
  have rw1 := congrArg (fun x => x.2.1) hrw
  have rw2 := congrArg (fun x => x.2.2) hrw
  dsimp only at rw0 rw1 rw2 t0 t1 t2 t3 t4 t5 t6
  have hi_w : i.val < wLit.toList.length := by simp [wLit_size, i.isLt]
  have hlen_ws : wLit.toList.length = slotIdxManyLit.toList.length := by
    simp [wLit_size, slotIdxMany_size]
  have hag := assembleRowsList_get (evalGroups M w (groupsLit.toList.map decodeGroup)).2.toArray
    wLit.toList slotIdxManyLit.toList i.val hi_w hlen_ws
  have hrw_eq : (wLit.toList[i.val]?).getD #[] = row wLit i.val := by simp [row]
  have hsi_eq : (slotIdxManyLit.toList[i.val]?).getD #[] = row slotIdxManyLit i.val := by simp [row]
  dsimp only at hag
  rw [hrw_eq, hsi_eq] at hag
  dsimp only [assembleWordMany]
  rw [hag.1, hag.2.1, hag.2.2]
  refine ⟨?_, ?_, ?_⟩
  · rw [t0, rawLeft, ← rw0]
  · simp only [Int.cast_add]; rw [t1, t2, t3, rawLeft, ← rw1]; ring
  · simp only [Int.cast_add]; rw [t4, t5, t6, rawLeft, ← rw2]; ring

#print axioms assembleWordMany_spec
end FrontierCLeftMany
