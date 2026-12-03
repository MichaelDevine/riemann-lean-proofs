/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import FrontierCDeadWords
import Frontier318CheckRows
import Frontier318Materialize
namespace FrontierCLeftAssemble
open FrontierMixedTable FrontierCubature FrontierSplitPrice Frontier318Linear Frontier318Product
set_option maxRecDepth 100000

def tden : ℤ := 29585285269414875000000000000000000000
def wden : ℤ := 567751475200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def lden : ℤ := 16797089355923124722073600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem lden_eq : lden = wden * tden := by decide

def sumChecked : List (Bool × ℤ) → Bool × ℤ
  | [] => (true, 0)
  | x :: xs =>
    let r := sumChecked xs
    (x.1 && r.1, x.2 + r.2)

theorem sumChecked_spec {α : Type} (xs : List α) (f : α → Bool × ℤ) (fq : α → ℚ)
    (hf : ∀ a ∈ xs, (f a).1 = true → ((f a).2 : ℚ) = (tden : ℚ) * fq a)
    (hok : (sumChecked (xs.map f)).1 = true) :
    ((sumChecked (xs.map f)).2 : ℚ) = (tden : ℚ) * (xs.map fq).sum := by
  induction xs with
  | nil => simp [sumChecked]
  | cons a xs ih =>
    simp only [List.map_cons, sumChecked, Bool.and_eq_true] at hok ⊢
    have h1 := hf a (by simp) hok.1
    have h2 := ih (fun b hb => hf b (by simp [hb])) hok.2
    push_cast
    rw [h1, h2, List.sum_cons]
    ring

def sharedChecked (E : List WP → ℕ → Bool × ℤ) (w : List ℕ) (j : ℕ) (ms : List ℕ) : Bool × ℤ :=
  let v := w.map fun c => (c, 0)
  match ms with
  | [] => E v j
  | [a] => sumChecked ((List.range w.length).map fun i => E (bumpAt v i (a + 1)) j)
  | [a, b] => sumChecked ((List.range w.length).map fun i =>
      sumChecked ((List.range w.length).map fun k =>
        if i = k then (true, 0) else E (bumpAt (bumpAt v i (a + 1)) k (b + 1)) j))
  | _ => (true, 0)

theorem sharedChecked_spec (E : List WP → ℕ → Bool × ℤ) (T_q : List WP → ℕ → ℚ)
    (hE : ∀ p j, (E p j).1 = true → ((E p j).2 : ℚ) = (tden : ℚ) * T_q p j)
    (w : List ℕ) (j : ℕ) (ms : List ℕ) (hok : (sharedChecked E w j ms).1 = true) :
    ((sharedChecked E w j ms).2 : ℚ) = (tden : ℚ) * sharedOf T_q w j ms := by
  unfold sharedChecked at hok
  unfold sharedChecked sharedOf
  match ms with
  | [] => exact hE _ j hok
  | [a] => exact sumChecked_spec _ _ _ (fun i _ hi => hE _ j hi) hok
  | [a, b] =>
    refine sumChecked_spec _ _ _ (fun i _ hi => ?_) hok
    refine sumChecked_spec _ _ _ (fun k _ hk => ?_) hi
    by_cases hik : i = k
    · simp [hik]
    · simp only [hik, ite_false] at hk ⊢
      exact hE _ j hk
  | _ :: _ :: _ :: _ => simp

def rowWeightsQ (m : List ℕ) (j : ℕ) : Array ℚ :=
  let ψ := FrontierWords.psi
  match m with
  | [] => #[1, θ / (j + 1 : ℚ), 0, 0, 0, 0, 0]
  | [a] => #[ψ ^ (a + 1), ψ ^ (a + 1) * (θ / (j + 1 : ℚ)), radial (a + 1) j, 0,
             -((a : ℚ) / (2 * ((a : ℚ) + 2))) * radial (a + 2) j, 0, 0]
  | [a, b] => #[ψ ^ (a + b + 2), ψ ^ (a + b + 2) * (θ / (j + 1 : ℚ)),
                ψ ^ (a + 1) * radial (b + 1) j, ψ ^ (b + 1) * radial (a + 1) j,
                ψ ^ (a + 1) * (-((b : ℚ) / (2 * ((b : ℚ) + 2))) * radial (b + 2) j),
                ψ ^ (b + 1) * (-((a : ℚ) / (2 * ((a : ℚ) + 2))) * radial (a + 2) j),
                beta (a + 1) (b + 1) * radial (a + b + 3) j]
  | _ => #[0, 0, 0, 0, 0, 0, 0]

def rowSlots (m : List ℕ) (j : ℕ) : Array (ℕ × List ℕ) :=
  match m with
  | [] => #[(j, []), (j + 1, []), (1, []), (1, []), (1, []), (1, []), (1, [])]
  | [a] => #[(j, [a]), (j + 1, [a]), (a + j + 2, []), (1, []), (a + j + 3, []), (1, []), (1, [])]
  | [a, b] => #[(j, [a, b]), (j + 1, [a, b]), (b + j + 2, [a]), (a + j + 2, [b]),
                (b + j + 3, [a]), (a + j + 3, [b]), (a + b + j + 4, [])]
  | _ => #[(1, []), (1, []), (1, []), (1, []), (1, []), (1, []), (1, [])]

theorem rowWeights_leftOf (S : ℕ → List ℕ → ℚ) (m : List ℕ) (j : ℕ) :
    let wq := rowWeightsQ m j
    let sl := rowSlots m j
    let c (t : ℕ) : ℚ := (wq[t]?).getD 0
    let g (t : ℕ) : ℚ := S ((sl[t]?).getD (1, [])).1 ((sl[t]?).getD (1, [])).2
    (c 0 * g 0, c 1 * g 1 + c 2 * g 2 + c 3 * g 3, c 4 * g 4 + c 5 * g 5 + c 6 * g 6) =
      leftOf S FrontierWords.psi θ beta radial m j := by
  rcases m with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;>
    simp only [rowWeightsQ, rowSlots, leftOf] <;>
    ext <;> simp <;> ring

def encodeSlot (km : ℕ × List ℕ) : Array ℤ :=
  match km.2 with
  | [] => #[(km.1 : ℤ)]
  | [a] => #[(km.1 : ℤ), (a : ℤ)]
  | [a, b] => #[(km.1 : ℤ), (a : ℤ), (b : ℤ)]
  | _ => #[1]

def decodeSlot (a : Array ℤ) : ℕ × List ℕ :=
  match a.toList with
  | [k] => (k.toNat, [])
  | [k, x] => (k.toNat, [x.toNat])
  | [k, x, y] => (k.toNat, [x.toNat, y.toNat])
  | _ => (1, [])

def uniqueSlotsDef : List (ℕ × List ℕ) :=
  (FrontierDetectors.rows.toList.flatMap fun r => (rowSlots r.1 r.2).toList).eraseDups

def slotTableDef : Rows := (uniqueSlotsDef.map encodeSlot).toArray
def slotIdxDef : Rows := Array.ofFn fun i : Fin 146 =>
  let r := FrontierDetectors.row i
  (rowSlots r.1 r.2).map fun km => (uniqueSlotsDef.idxOf km : ℤ)
def wDef : Rows := Array.ofFn fun i : Fin 146 =>
  let r := FrontierDetectors.row i
  (rowWeightsQ r.1 r.2).map fun q => ((wden : ℚ) * q).num

set_option maxRecDepth 100000 in
frontier_trial slotTableLit := slotTableDef
set_option maxRecDepth 100000 in
frontier_trial slotIdxLit := slotIdxDef
set_option maxRecDepth 100000 in
frontier_trial wLit := wDef

def cellMetaOk (i t : ℕ) : Bool :=
  let r := (FrontierDetectors.rows[i]?).getD ([], 1)
  let idx := (item (row slotIdxLit i) t).toNat
  decide (idx < slotTableLit.size ∧
    decodeSlot (row slotTableLit idx) = ((rowSlots r.1 r.2)[t]?).getD (1, []) ∧
    ((item (row wLit i) t : ℤ) : ℚ) = (wden : ℚ) * ((rowWeightsQ r.1 r.2)[t]?).getD 0)

def checkRowMeta (i : ℕ) : Bool := (List.range 7).all (cellMetaOk i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
frontier_rows metaRowsOk 146 checkRowMeta

theorem cellMeta_spec (i : Fin 146) (t : ℕ) (ht : t < 7) :
    let r := FrontierDetectors.row i
    let idx := (item (row slotIdxLit i.val) t).toNat
    idx < slotTableLit.size ∧
    decodeSlot (row slotTableLit idx) = ((rowSlots r.1 r.2)[t]?).getD (1, []) ∧
    ((item (row wLit i.val) t : ℤ) : ℚ) = (wden : ℚ) * ((rowWeightsQ r.1 r.2)[t]?).getD 0 := by
  have h0 : checkRowMeta i.val = true := all_get metaRowsOk i.isLt
  have h1 := of_decide_eq_true (List.all_eq_true.mp (by simpa [checkRowMeta] using h0) t (List.mem_range.mpr ht))
  have sz : i.val < FrontierDetectors.rows.size := i.isLt
  have hr : (FrontierDetectors.rows[i.val]?).getD ([], 1) = FrontierDetectors.row i := by
    simp [FrontierDetectors.row, Array.getElem?_eq_getElem sz]
  simpa only [cellMetaOk, decide_eq_true_eq, hr] using h1

def assembleWordChecked (E : List WP → ℕ → Bool × ℤ) (w : List ℕ) : Bool × Array ℤ :=
  let sh : Array (Bool × ℤ) := slotTableLit.map (fun a =>
    let km := decodeSlot a
    sharedChecked E w km.1 km.2)
  let ok := sh.toList.all Prod.fst
  let vals := Array.ofFn fun k : Fin 438 =>
    let i := k.val / 3
    let c := k.val % 3
    let rw := row wLit i
    let si := row slotIdxLit i
    let g (t : ℕ) : ℤ := ((sh[(item si t).toNat]?).getD (false, 0)).2
    if c = 0 then item rw 0 * g 0
    else if c = 1 then item rw 1 * g 1 + item rw 2 * g 2 + item rw 3 * g 3
    else item rw 4 * g 4 + item rw 5 * g 5 + item rw 6 * g 6
  (ok, vals)

private theorem term_spec (E : List WP → ℕ → Bool × ℤ) (T_q : List WP → ℕ → ℚ)
    (hE : ∀ p j, (E p j).1 = true → ((E p j).2 : ℚ) = (tden : ℚ) * T_q p j)
    (w : List ℕ)
    (hok : ((slotTableLit.map fun a => let km := decodeSlot a; sharedChecked E w km.1 km.2).toList.all Prod.fst) = true)
    (i : Fin 146) (t : ℕ) (ht : t < 7) :
    let sh := slotTableLit.map fun a => let km := decodeSlot a; sharedChecked E w km.1 km.2
    let r := FrontierDetectors.row i
    let idx := (item (row slotIdxLit i.val) t).toNat
    ((item (row wLit i.val) t * ((sh[idx]?).getD (false, 0)).2 : ℤ) : ℚ) =
      (lden : ℚ) * (((rowWeightsQ r.1 r.2)[t]?).getD 0 *
        sharedOf T_q w ((rowSlots r.1 r.2)[t]?.getD (1, [])).1 ((rowSlots r.1 r.2)[t]?.getD (1, [])).2) := by
  obtain ⟨hidx, hdec, hw⟩ := cellMeta_spec i t ht
  set f := fun a : Array ℤ => let km := decodeSlot a; sharedChecked E w km.1 km.2
  set sh := slotTableLit.map f
  set idx := (item (row slotIdxLit i.val) t).toNat
  have hsh_sz : idx < sh.size := by simpa [sh] using hidx
  have hrow : row slotTableLit idx = slotTableLit[idx]'hidx := by
    simp [row, Array.getElem?_eq_getElem hidx]
  have hget : (sh[idx]?).getD (false, 0) = f (row slotTableLit idx) := by
    simp [sh, Array.getElem?_eq_getElem hsh_sz, Array.getElem_map, hrow]
  have hmem : sh[idx]'hsh_sz ∈ sh.toList := Array.getElem_mem_toList hsh_sz
  have hfok : (f (row slotTableLit idx)).1 = true := by
    have ha := List.all_eq_true.mp hok (sh[idx]'hsh_sz) hmem
    simpa [sh, Array.getElem_map, hrow] using ha
  have hs := sharedChecked_spec E T_q hE w (decodeSlot (row slotTableLit idx)).1
    (decodeSlot (row slotTableLit idx)).2 hfok
  dsimp only
  rw [hget, Int.cast_mul, hw, hs, hdec, lden_eq, Int.cast_mul]
  ring

theorem assembleWordChecked_spec (E : List WP → ℕ → Bool × ℤ) (T_q : List WP → ℕ → ℚ)
    (hE : ∀ p j, (E p j).1 = true → ((E p j).2 : ℚ) = (tden : ℚ) * T_q p j)
    (w : List ℕ) (hok : (assembleWordChecked E w).1 = true) (i : Fin 146) :
    let vals := (assembleWordChecked E w).2
    let q := rawLeft T_q (FrontierDetectors.row i) w
    ((item vals (3 * i.val) : ℚ) = (lden : ℚ) * q.1) ∧
    ((item vals (3 * i.val + 1) : ℚ) = (lden : ℚ) * q.2.1) ∧
    ((item vals (3 * i.val + 2) : ℚ) = (lden : ℚ) * q.2.2) := by
  have hok' : ((slotTableLit.map fun a => let km := decodeSlot a; sharedChecked E w km.1 km.2).toList.all Prod.fst) = true := hok
  have t0 := term_spec E T_q hE w hok' i 0 (by decide)
  have t1 := term_spec E T_q hE w hok' i 1 (by decide)
  have t2 := term_spec E T_q hE w hok' i 2 (by decide)
  have t3 := term_spec E T_q hE w hok' i 3 (by decide)
  have t4 := term_spec E T_q hE w hok' i 4 (by decide)
  have t5 := term_spec E T_q hE w hok' i 5 (by decide)
  have t6 := term_spec E T_q hE w hok' i 6 (by decide)
  have hrw := rowWeights_leftOf (sharedOf T_q w) (FrontierDetectors.row i).1 (FrontierDetectors.row i).2
  have rw0 := congrArg Prod.fst hrw
  have rw1 := congrArg (fun x => x.2.1) hrw
  have rw2 := congrArg (fun x => x.2.2) hrw
  dsimp only at rw0 rw1 rw2 t0 t1 t2 t3 t4 t5 t6
  have b0 : 3 * i.val < 438 := by omega
  have b1 : 3 * i.val + 1 < 438 := by omega
  have b2 : 3 * i.val + 2 < 438 := by omega
  have d0 : (3 * i.val) / 3 = i.val ∧ (3 * i.val) % 3 = 0 := by omega
  have d1 : (3 * i.val + 1) / 3 = i.val ∧ (3 * i.val + 1) % 3 = 1 := by omega
  have d2 : (3 * i.val + 2) / 3 = i.val ∧ (3 * i.val + 2) % 3 = 2 := by omega
  have getFn (k : ℕ) (hk : k < 438) (f : Fin 438 → ℤ) : item (Array.ofFn f) k = f ⟨k, hk⟩ := by
    simp [item, Array.getElem?_ofFn, hk]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [assembleWordChecked]
    rw [getFn (3 * i.val) b0]
    simp only [d0.1, d0.2, ite_true]
    rw [t0, rawLeft, ← rw0]
  · dsimp only [assembleWordChecked]
    rw [getFn (3 * i.val + 1) b1]
    simp only [d1.1, d1.2, show ¬(1 = 0) by decide, ite_false, ite_true, Int.cast_add]
    rw [t1, t2, t3, rawLeft, ← rw1]
    ring
  · dsimp only [assembleWordChecked]
    rw [getFn (3 * i.val + 2) b2]
    simp only [d2.1, d2.2, show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, ite_false, Int.cast_add]
    rw [t4, t5, t6, rawLeft, ← rw2]
    ring

#print axioms assembleWordChecked_spec
end FrontierCLeftAssemble
