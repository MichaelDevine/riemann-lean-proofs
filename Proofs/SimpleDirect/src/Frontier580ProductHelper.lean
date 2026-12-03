/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Shared zero-`delta`-unfolding `Strict`-forced Kronecker matrix-product and linear
   transpose verifier for the W = 580 (> 71.5004%) certificate. -/
import Frontier318Materialize
import Frontier318ProductSound
namespace Frontier580ProductHelper
open Frontier318Product Frontier318Packed FortyBoxArray
open BigOperators

inductive StrictH (α : Type) where
  | val (x : α)
  | dummy

def forceNatH : ℕ → StrictH ℕ
  | 0 => .val 0
  | .succ k => .val (.succ k)

theorem forceNatH_eq (n : ℕ) : forceNatH n = .val n := by cases n <;> rfl

def forceIntH : ℤ → StrictH ℤ
  | .ofNat n => match forceNatH n with | .val m => .val (.ofNat m) | .dummy => .dummy
  | .negSucc n => match forceNatH n with | .val m => .val (.negSucc m) | .dummy => .dummy

theorem forceIntH_eq (x : ℤ) : forceIntH x = .val x := by
  cases x <;> simp [forceIntH, forceNatH_eq]

def strictSpineH {α : Type} : List α → StrictH (List α)
  | [] => .val []
  | x :: xs =>
    match strictSpineH xs with
    | .val xs' => .val (x :: xs')
    | .dummy => .dummy

theorem strictSpineH_eq {α : Type} : ∀ xs : List α, strictSpineH xs = .val xs
  | [] => rfl
  | _ :: xs => by simp only [strictSpineH, strictSpineH_eq xs]

def strictIntListH : List ℤ → StrictH (List ℤ)
  | [] => .val []
  | x :: xs =>
    match forceIntH x, strictIntListH xs with
    | .val x', .val xs' => .val (x' :: xs')
    | _, _ => .dummy

theorem strictIntListH_eq : ∀ xs : List ℤ, strictIntListH xs = .val xs
  | [] => rfl
  | x :: xs => by simp only [strictIntListH, forceIntH_eq x, strictIntListH_eq xs]

def eqIntH : ℤ → ℤ → Bool
  | .ofNat a, .ofNat b => Nat.beq a b
  | .negSucc a, .negSucc b => Nat.beq a b
  | _, _ => false

theorem eqIntH_eq {x y : ℤ} (h : eqIntH x y = true) : x = y := by
  cases x <;> cases y <;> simp [eqIntH] at h <;> simp [h]

def eqListIntH : List ℤ → List ℤ → Bool
  | [], [] => true
  | x :: xs, y :: ys => eqIntH x y && eqListIntH xs ys
  | _, _ => false

theorem eqListIntH_eq : ∀ {xs ys : List ℤ}, eqListIntH xs ys = true → xs = ys
  | [], [], _ => rfl
  | _ :: _, [], h => by simp [eqListIntH] at h
  | [], _ :: _, h => by simp [eqListIntH] at h
  | _ :: _, _ :: _, h => by
    simp only [eqListIntH, Bool.and_eq_true] at h
    rw [eqIntH_eq h.1, eqListIntH_eq h.2]

def eqMatIntH : List (List ℤ) → List (List ℤ) → Bool
  | [], [] => true
  | r1 :: rs1, r2 :: rs2 => eqListIntH r1 r2 && eqMatIntH rs1 rs2
  | _, _ => false

theorem eqMatIntH_eq : ∀ {m1 m2 : List (List ℤ)}, eqMatIntH m1 m2 = true → m1 = m2
  | [], [], _ => rfl
  | _ :: _, [], h => by simp [eqMatIntH] at h
  | [], _ :: _, h => by simp [eqMatIntH] at h
  | _ :: _, _ :: _, h => by
    simp only [eqMatIntH, Bool.and_eq_true] at h
    rw [eqListIntH_eq h.1, eqMatIntH_eq h.2]

def transposeLH (n : ℕ) : List (List ℤ) → List (List ℤ)
  | [] => List.replicate n []
  | r :: rs => List.zipWith List.cons r (transposeLH n rs)

theorem transposeLH_length (n : ℕ) : ∀ rows : List (List ℤ), (∀ r ∈ rows, r.length = n) →
    (transposeLH n rows).length = n
  | [], _ => by simp [transposeLH]
  | r :: rs, h => by
    simp only [transposeLH, List.length_zipWith]
    rw [transposeLH_length n rs (fun x hx => h x (by simp [hx])), h r (by simp)]
    simp

theorem transposeLH_getD (n : ℕ) : ∀ rows : List (List ℤ), (∀ r ∈ rows, r.length = n) →
    ∀ i j : ℕ, ((transposeLH n rows).getD j []).getD i 0 = (rows.getD i []).getD j 0
  | [], _, _, _ => by
    simp only [transposeLH, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> simp
  | r :: rs, h, i, j => by
    have hr : r.length = n := h r (by simp)
    have hrs : ∀ x ∈ rs, x.length = n := fun x hx => h x (by simp [hx])
    have hT : (transposeLH n rs).length = n := transposeLH_length n rs hrs
    have ih := transposeLH_getD n rs hrs
    simp only [transposeLH]
    by_cases hj : j < n
    · have hj1 : j < r.length := by omega
      have hj2 : j < (transposeLH n rs).length := by omega
      have hz : (List.zipWith List.cons r (transposeLH n rs))[j]? =
          some (r[j] :: (transposeLH n rs)[j]) := by
        simp [List.getElem?_zipWith, List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2]
      simp only [List.getD_eq_getElem?_getD]
      rw [hz, Option.getD_some]
      cases i with
      | zero => simp [List.getElem?_eq_getElem hj1]
      | succ i =>
        have := ih i j
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2, Option.getD_some] at this
        simpa using this
    · have hlen : (List.zipWith List.cons r (transposeLH n rs)).length = n := by
        simp [List.length_zipWith, hr, hT]
      have h1 : (List.zipWith List.cons r (transposeLH n rs)).getD j [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [h1]
      have h2 : ((r :: rs).getD i []).getD j 0 = 0 := by
        have hrow : ((r :: rs).getD i []).length ≤ n := by
          cases hi : (r :: rs)[i]? with
          | none => simp [List.getD_eq_getElem?_getD, hi]
          | some x =>
            have hx : x ∈ r :: rs := List.mem_of_getElem? hi
            simp [List.getD_eq_getElem?_getD, hi, h x hx]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [h2]; simp

theorem get_eq_getDH (c : FortyBoxArray.Rows) (i j : ℕ) :
    FortyBoxRitzInt.get c i j = ((c.toList.map Array.toList).getD i []).getD j 0 := by
  unfold FortyBoxRitzInt.get
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList]
  cases c.toList[i]? <;> simp

theorem read_transpose_of_listsH (a c : FortyBoxArray.Rows) (m n : ℕ)
    (hrect : ∀ r ∈ a.toList, r.size = n)
    (h : c.toList.map Array.toList = transposeLH n (a.toList.map Array.toList)) :
    (FortyBoxArray.read c : Matrix (Fin n) (Fin m) ℤ) =
      (FortyBoxArray.read a : Matrix (Fin m) (Fin n) ℤ).transpose := by
  have hrows : ∀ r ∈ a.toList.map Array.toList, r.length = n := by
    intro r hr; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr; simpa using hrect x hx
  apply Matrix.ext; intro i j
  simp only [FortyBoxArray.read, Matrix.transpose_apply]
  rw [get_eq_getDH, get_eq_getDH, h, transposeLH_getD n _ hrows]

def mulZeroH (x y : ℤ) : ℤ :=
  match x with
  | .ofNat 0 => 0
  | _ => x * y

theorem mulZeroH_eq : ∀ (x y : ℤ), mulZeroH x y = x * y
  | .ofNat 0, y => by change (0 : ℤ) = (0 : ℤ) * y; simp
  | .ofNat (_ + 1), _ => rfl
  | .negSucc _, _ => rfl

def dotListH : List ℤ → List ℤ → ℤ
  | x :: xs, y :: ys => mulZeroH x y + dotListH xs ys
  | _, _ => 0

theorem dotListH_eq_sum : ∀ (xs ys : List ℤ) (n : ℕ),
    xs.length = n → ys.length = n →
    dotListH xs ys = ∑ k ∈ Finset.range n, (xs[k]?).getD 0 * (ys[k]?).getD 0
  | [], [], 0, _, _ => by simp [dotListH]
  | _ :: xs, _ :: ys, n + 1, hx, hy => by
    have hx' : xs.length = n := by simp at hx; exact hx
    have hy' : ys.length = n := by simp at hy; exact hy
    rw [dotListH, mulZeroH_eq, dotListH_eq_sum xs ys n hx' hy', Finset.sum_range_succ']
    simp [add_comm]
  | [], _ :: _, 0, _, hy => by simp at hy
  | _ :: _, [], 0, hx, _ => by simp at hx
  | [], _, _ + 1, hx, _ => by simp at hx
  | _ :: _, [], _ + 1, _, hy => by simp at hy

def checkPackSliceH (base : ℤ) (w bnd : ℕ) : List (Array ℤ) → List ℤ → ℕ → Bool
  | _, _, 0 => true
  | rb :: rbs, p :: ps, k + 1 =>
    let lb := rb.toList
    (Nat.beq lb.length w && lb.all (fun v => Nat.ble v.natAbs bnd) && eqIntH (codeList base lb) p) &&
      checkPackSliceH base w bnd rbs ps k
  | _, _, _ + 1 => false

theorem checkPackSliceH_spec (base : ℤ) (w bnd : ℕ) :
    ∀ (rbs : List (Array ℤ)) (ps : List ℤ) (L k : ℕ),
      checkPackSliceH base w bnd rbs ps L = true → k < L →
      let lb := ((rbs[k]?).getD #[]).toList
      lb.length = w ∧ (∀ j < w, |(lb[j]?).getD 0| ≤ (bnd : ℤ)) ∧ (ps[k]?).getD 0 = codeList base lb
  | _, _, 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | [], _, _ + 1, _, h, _ => by simp [checkPackSliceH] at h
  | _ :: _, [], _ + 1, _, h, _ => by simp [checkPackSliceH] at h
  | rb :: _, _ :: _, _ + 1, 0, h, _ => by
    simp only [checkPackSliceH, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, Nat.ble_eq] at h
    refine ⟨h.1.1.1, fun j hj => ?_, (eqIntH_eq h.1.2).symm⟩
    have hj' : j < rb.toList.length := h.1.1.1 ▸ hj
    simp only [List.getElem?_cons_zero, Option.getD_some, List.getElem?_eq_getElem hj']
    rw [Int.abs_eq_natAbs]; exact_mod_cast h.1.1.2 rb.toList[j] (List.getElem_mem hj')
  | _ :: rbs, _ :: ps, L + 1, k + 1, h, hk => by
    simp only [checkPackSliceH, Bool.and_eq_true] at h
    simpa using checkPackSliceH_spec base w bnd rbs ps L k h.2 (by omega)

def checkDotSliceH (base : ℤ) (n w bndA bndC : ℕ) (pb : List ℤ) :
    List (Array ℤ) → List (Array ℤ) → ℕ → Bool
  | _, _, 0 => true
  | ra :: ras, rc :: rcs, k + 1 =>
    let la := ra.toList
    let lc := rc.toList
    (Nat.beq la.length n && la.all (fun v => Nat.ble v.natAbs bndA) &&
     Nat.beq lc.length w && lc.all (fun v => Nat.ble v.natAbs bndC) &&
     eqIntH (codeList base lc) (dotListH la pb)) &&
      checkDotSliceH base n w bndA bndC pb ras rcs k
  | _, _, _ + 1 => false

theorem checkDotSliceH_spec (base : ℤ) (n w bndA bndC : ℕ) (pb : List ℤ) :
    ∀ (ras rcs : List (Array ℤ)) (L k : ℕ),
      checkDotSliceH base n w bndA bndC pb ras rcs L = true → k < L →
      let la := ((ras[k]?).getD #[]).toList
      let lc := ((rcs[k]?).getD #[]).toList
      la.length = n ∧ (∀ j < n, |(la[j]?).getD 0| ≤ (bndA : ℤ)) ∧
      lc.length = w ∧ (∀ j < w, |(lc[j]?).getD 0| ≤ (bndC : ℤ)) ∧
      codeList base lc = dotListH la pb
  | _, _, 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | [], _, _ + 1, _, h, _ => by simp [checkDotSliceH] at h
  | _ :: _, [], _ + 1, _, h, _ => by simp [checkDotSliceH] at h
  | ra :: _, rc :: _, _ + 1, 0, h, _ => by
    simp only [checkDotSliceH, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, Nat.ble_eq] at h
    rcases h with ⟨⟨⟨⟨⟨hla, hba⟩, hlc⟩, hbc⟩, heq⟩, _⟩
    refine ⟨hla, fun j hj => ?_, hlc, fun j hj => ?_, eqIntH_eq heq⟩
    · have hj' : j < ra.toList.length := hla ▸ hj
      simp only [List.getElem?_cons_zero, Option.getD_some, List.getElem?_eq_getElem hj']
      rw [Int.abs_eq_natAbs]; exact_mod_cast hba ra.toList[j] (List.getElem_mem hj')
    · have hj' : j < rc.toList.length := hlc ▸ hj
      simp only [List.getElem?_cons_zero, Option.getD_some, List.getElem?_eq_getElem hj']
      rw [Int.abs_eq_natAbs]; exact_mod_cast hbc rc.toList[j] (List.getElem_mem hj')
  | _ :: ras, _ :: rcs, L + 1, k + 1, h, hk => by
    simp only [checkDotSliceH, Bool.and_eq_true] at h
    simpa using checkDotSliceH_spec base n w bndA bndC pb ras rcs L k h.2 (by omega)

theorem checkPackSliceH_take (base : ℤ) (w bnd : ℕ) :
    ∀ (rbs : List (Array ℤ)) (ps : List ℤ) (L : ℕ),
      checkPackSliceH base w bnd rbs (ps.take L) L = checkPackSliceH base w bnd rbs ps L
  | _, _, 0 => by simp [checkPackSliceH]
  | [], [], _ + 1 => by simp [checkPackSliceH]
  | [], _ :: _, _ + 1 => by simp [checkPackSliceH]
  | _ :: _, [], _ + 1 => by simp [checkPackSliceH]
  | rb :: rbs, p :: ps, k + 1 => by
    simp only [List.take_succ_cons, checkPackSliceH, checkPackSliceH_take base w bnd rbs ps k]

def runPackBatchH (bits w bitsB slice start : ℕ) (bTab : FortyBoxArray.Rows) (pb : List ℤ) : Bool :=
  match forceIntH (Int.ofNat (2 ^ bits)), forceNatH (2 ^ bitsB), strictIntListH ((pb.drop start).take slice) with
  | .val base, .val bnd, .val pb' =>
    checkPackSliceH base w bnd (bTab.toList.drop start) pb' slice
  | _, _, _ => false

theorem runPackBatchH_eq (bits w bitsB slice start : ℕ) (bTab : FortyBoxArray.Rows) (pb : List ℤ) :
    runPackBatchH bits w bitsB slice start bTab pb =
      checkPackSliceH (Int.ofNat (2 ^ bits)) w (2 ^ bitsB) (bTab.toList.drop start) (pb.drop start) slice := by
  unfold runPackBatchH
  rw [forceIntH_eq, forceNatH_eq, strictIntListH_eq]
  dsimp only
  rw [checkPackSliceH_take]

def runDotBatchH (bits n w bitsA bitsC slice start : ℕ)
    (pb : List ℤ) (aTab cTab : FortyBoxArray.Rows) : Bool :=
  match forceIntH (Int.ofNat (2 ^ bits)), forceNatH (2 ^ bitsA), forceNatH (2 ^ bitsC), strictIntListH pb with
  | .val base, .val bndA, .val bndC, .val pb' =>
    checkDotSliceH base n w bndA bndC pb' (aTab.toList.drop start) (cTab.toList.drop start) slice
  | _, _, _, _ => false

theorem runDotBatchH_eq (bits n w bitsA bitsC slice start : ℕ)
    (pb : List ℤ) (aTab cTab : FortyBoxArray.Rows) :
    runDotBatchH bits n w bitsA bitsC slice start pb aTab cTab =
      checkDotSliceH (Int.ofNat (2 ^ bits)) n w (2 ^ bitsA) (2 ^ bitsC) pb
        (aTab.toList.drop start) (cTab.toList.drop start) slice := by
  unfold runDotBatchH
  rw [forceIntH_eq, forceNatH_eq, forceNatH_eq, strictIntListH_eq]

theorem read_eq_row_colH (t : FortyBoxArray.Rows) {m w : ℕ} (i : Fin m) (j : Fin w) :
    (read t : Matrix (Fin m) (Fin w) ℤ) i j = (((t.toList[i.val]?).getD #[]).toList[j.val]?).getD 0 := by
  unfold FortyBoxArray.read FortyBoxRitzInt.get
  simp only [Array.getElem?_toList]

theorem mul_of_pack_and_dot {bits m n w bitsA bitsB bitsC : ℕ}
    {aTab bTab cTab : FortyBoxArray.Rows} {pb : List ℤ}
    (hpbLen : pb.length = n)
    (hpack : ∀ k < n,
      let lb := ((bTab.toList[k]?).getD #[]).toList
      lb.length = w ∧ (∀ j < w, |(lb[j]?).getD 0| ≤ ((2 ^ bitsB : ℕ) : ℤ)) ∧ (pb[k]?).getD 0 = codeList (Int.ofNat (2 ^ bits)) lb)
    (hdotAll : ∀ i < m,
      let la := ((aTab.toList[i]?).getD #[]).toList
      let lc := ((cTab.toList[i]?).getD #[]).toList
      la.length = n ∧ (∀ k < n, |(la[k]?).getD 0| ≤ ((2 ^ bitsA : ℕ) : ℤ)) ∧
      lc.length = w ∧ (∀ j < w, |(lc[j]?).getD 0| ≤ ((2 ^ bitsC : ℕ) : ℤ)) ∧
      codeList (Int.ofNat (2 ^ bits)) lc = dotListH la pb)
    (hprod : (n : ℤ) * ((2 : ℤ) ^ bitsA * (2 : ℤ) ^ bitsB) < (2 : ℤ) ^ (bits - 1))
    (hc_lt : (2 : ℤ) ^ bitsC < (2 : ℤ) ^ (bits - 1))
    (hbits : 1 ≤ bits) :
    (read cTab : Matrix (Fin m) (Fin w) ℤ) =
      (read aTab : Matrix (Fin m) (Fin n) ℤ) * (read bTab : Matrix (Fin n) (Fin w) ℤ) := by
  apply Matrix.ext; intro i j
  rw [read_eq_row_colH, Matrix.mul_apply]
  obtain ⟨hla, hba, hlc, hbc, hdot⟩ := hdotAll i.val i.isLt
  have hbase : (Int.ofNat (2 ^ bits) : ℤ) = (2 : ℤ) ^ bits := by simp
  rw [code_as_sum, hlc, hbase, dotListH_eq_sum _ _ n hla hpbLen] at hdot
  have hdot2 : encode (2 ^ bits) (fun t => ((((cTab.toList[i.val]?).getD #[]).toList)[t]?).getD 0) w =
      ∑ k ∈ Finset.range n, ((((aTab.toList[i.val]?).getD #[]).toList)[k]?).getD 0 *
        encode (2 ^ bits) (fun t => ((((bTab.toList[k]?).getD #[]).toList)[t]?).getD 0) w := by
    rw [hdot]
    apply Finset.sum_congr rfl; intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    obtain ⟨hlbk, _, hpbk⟩ := hpack k hkn
    rw [hpbk, code_as_sum, hlbk, hbase]
  let bias : ℤ := (2 : ℤ) ^ (bits - 1)
  have h2bits : (2 : ℤ) ^ bits = 2 * bias := by
    conv_lhs => rw [show bits = (bits - 1) + 1 by omega, pow_succ']
  have hboundP : ∀ t < w,
      0 ≤ (∑ k ∈ Finset.range n, ((((aTab.toList[i.val]?).getD #[]).toList)[k]?).getD 0 *
            ((((bTab.toList[k]?).getD #[]).toList)[t]?).getD 0) + bias ∧
      (∑ k ∈ Finset.range n, ((((aTab.toList[i.val]?).getD #[]).toList)[k]?).getD 0 *
            ((((bTab.toList[k]?).getD #[]).toList)[t]?).getD 0) + bias < (2 : ℤ) ^ bits := by
    intro t ht
    have hsumAbs : |∑ k ∈ Finset.range n, ((((aTab.toList[i.val]?).getD #[]).toList)[k]?).getD 0 *
        ((((bTab.toList[k]?).getD #[]).toList)[t]?).getD 0| ≤ (n : ℤ) * ((2 : ℤ) ^ bitsA * (2 : ℤ) ^ bitsB) := by
      calc
        _ ≤ ∑ k ∈ Finset.range n, |((((aTab.toList[i.val]?).getD #[]).toList)[k]?).getD 0 *
              ((((bTab.toList[k]?).getD #[]).toList)[t]?).getD 0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range n, ((2 : ℤ) ^ bitsA * (2 : ℤ) ^ bitsB) := by
              apply Finset.sum_le_sum; intro k hk
              have hkn : k < n := Finset.mem_range.mp hk
              rw [abs_mul]
              exact mul_le_mul (by simpa using hba k hkn) (by simpa using (hpack k hkn).2.1 t ht) (abs_nonneg _) (by positivity)
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rcases abs_le.mp hsumAbs with ⟨hlo, hhi⟩
    rw [h2bits]; constructor <;> linarith
  have hboundC : ∀ t < w,
      0 ≤ ((((cTab.toList[i.val]?).getD #[]).toList)[t]?).getD 0 + bias ∧
      ((((cTab.toList[i.val]?).getD #[]).toList)[t]?).getD 0 + bias < (2 : ℤ) ^ bits := by
    intro t ht
    have hc1 : |((((cTab.toList[i.val]?).getD #[]).toList)[t]?).getD 0| ≤ (2 : ℤ) ^ bitsC := by simpa using hbc t ht
    rcases abs_le.mp hc1 with ⟨hlo, hhi⟩
    rw [h2bits]; constructor <;> linarith
  have fin := product_digit _ n w j.val bits bias
    (fun k => ((((aTab.toList[i.val]?).getD #[]).toList)[k]?).getD 0)
    (fun k t => ((((bTab.toList[k]?).getD #[]).toList)[t]?).getD 0)
    j.isLt hboundP hdot2
  rw [digit_encode _ bits w j.val bias j.isLt hboundC, Finset.sum_range] at fin
  rw [fin]
  apply Finset.sum_congr rfl; intro k _
  rw [← read_eq_row_colH aTab i k, ← read_eq_row_colH bTab k j]

end Frontier580ProductHelper
