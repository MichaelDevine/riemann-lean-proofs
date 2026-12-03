/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Pure soundness theorems for fast integer verification of the unmarked short-detector tables:
   1. `shortGram_of_check` (`6 x 6` unmarked Gram tables `shortGramQ c`).
   2. `shortMixedWord_eq_splits` (signed split-contraction identity for `shortMixedWord H n q` on `q.length <= 4`).
   3. `truncShort_of_check` and `cBenInl_of_check` (`6 x 580` word-column mixed tables via 70-bit integer corner sums). -/
import ShortMixedWords
import Frontier580Right4
namespace FrontierShortMixedProof5
open FrontierMixedTable FrontierSplitPrice FrontierCubature
open FortyBoxMarked Frontier318Linear Frontier580 Frontier580Right4 Frontier580ProductHelper
open scoped BigOperators
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

noncomputable section
set_option maxHeartbeats 0

/-! ### 2. `6 x 6` Short Gram Verifier -/

def checkShortGram (c : ℕ) (den : ℤ) (tab : FortyBoxArray.Rows) : Bool :=
  (tab.size == 6) &&
  let ts := FortyBoxGram.terms [] []
  let th := shortTheta c
  (List.range 6).all fun i =>
    let r := row tab i
    (r.size == 6) &&
    (List.range 6).all fun j =>
      let prod : ℚ := (den : ℚ) * (ts.map (FortyBoxGram.evalTerm (i + 1) (j + 1) th)).sum
      Nat.beq prod.den 1 && eqIntH (item r j) prod.num

theorem shortGram_of_check (c : ℕ) (den : ℤ) (tab : FortyBoxArray.Rows)
    (h : checkShortGram c den tab = true) (i j : Fin 6) :
    ((FortyBoxArray.read tab i j : ℤ) : ℚ) = (den : ℚ) * shortGramQ c i j := by
  simp only [checkShortGram, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Nat.beq_eq] at h
  obtain ⟨hd1, hnum⟩ := (h.2 i.val (List.mem_range.mpr i.isLt)).2 j.val (List.mem_range.mpr j.isLt)
  have heq := eqIntH_eq hnum
  have hread : FortyBoxArray.read tab i j = item (row tab i.val) j.val := rfl
  rw [hread, heq]
  set prod : ℚ := (den : ℚ) * ((FortyBoxGram.terms [] []).map (FortyBoxGram.evalTerm (i.val + 1) (j.val + 1) (shortTheta c))).sum
  have hrat := Rat.num_div_den prod
  rw [hd1, Nat.cast_one, div_one] at hrat
  exact hrat

/-! ### 3. Subset-Split Contraction Identity for `shortMixedWord H n q` (`q.length <= 4`) -/

def shortLeft (H : ℚ) (n : ℕ) (l : List ℕ) : Triple :=
  (truncH H (l.map (fun x => (x, 0))) (n + 1),
   (FrontierWords.psi * H / (((n + 1 : ℕ) : ℚ) + 1)) * truncH H (l.map (fun x => (x, 0))) (n + 1 + 1),
   0)

private theorem selected_zero_eq_actWords : ∀ (d : ℕ) (c : Fin d → ℕ) (s : Fin d → Bool),
    selected d c (fun _ => 0) s = (actWords d c s).map (fun x => (x, 0))
  | 0, _, _ => rfl
  | d + 1, c, s => by
    simp only [selected, actWords]
    rw [selected_zero_eq_actWords d (fun i => c i.succ) (fun i => s i.succ)]
    cases s 0 <;> simp

private def specF_sum {d : ℕ} (c : Fin d → ℕ) (s : Fin d → Bool) : ℚ :=
  1 / 2 * spectators d c (fun _ => 0) s +
  (∑ i, (-FrontierWords.psi * indQ s i) * spectators d c (e1 i) s) +
  (∑ i, ∑ k, (FrontierWords.psi ^ 2 / 2 * indQ s i * indQ s k) * spectators d c (e2 i k) s) +
  (∑ i, (-FrontierWords.psi ^ 2 * indQ s i) * spectators d c (e11 i) s)

private def specH_sum {d : ℕ} (c : Fin d → ℕ) (s : Fin d → Bool) : ℚ :=
  spectators d c (fun _ => 0) s +
  (∑ i, (-FrontierWords.psi * indQ s i) * spectators d c (e1 i) s)

private theorem priceH_split {d : ℕ} (H : ℚ) (n : ℕ) (c : Fin d → ℕ) (s : Fin d → Bool) :
    priceH H n c s =
      specF_sum c s * truncH H ((actWords d c s).map (fun x => (x, 0))) (n + 1) +
      (FrontierWords.psi * H / (((n + 1 : ℕ) : ℚ) + 1)) *
        specH_sum c s * truncH H ((actWords d c s).map (fun x => (x, 0))) (n + 1 + 1) := by
  unfold priceH specF_sum specH_sum
  rw [selected_zero_eq_actWords]
  set ρ : ℚ := FrontierWords.psi * H / (((n + 1 : ℕ) : ℚ) + 1)
  set T1 := truncH H ((actWords d c s).map (fun x => (x, 0))) (n + 1)
  set T2 := truncH H ((actWords d c s).map (fun x => (x, 0))) (n + 1 + 1)
  have h1 : (∑ i, (-FrontierWords.psi * indQ s i) * (spectators d c (e1 i) s * T1)) =
      (∑ i, (-FrontierWords.psi * indQ s i) * spectators d c (e1 i) s) * T1 := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 : (∑ i, ∑ k, (FrontierWords.psi ^ 2 / 2 * indQ s i * indQ s k) * (spectators d c (e2 i k) s * T1)) =
      (∑ i, ∑ k, (FrontierWords.psi ^ 2 / 2 * indQ s i * indQ s k) * spectators d c (e2 i k) s) * T1 := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  have h3 : (∑ i, (-FrontierWords.psi ^ 2 * indQ s i) * (spectators d c (e11 i) s * T1)) =
      (∑ i, (-FrontierWords.psi ^ 2 * indQ s i) * spectators d c (e11 i) s) * T1 := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  have h4 : (∑ i, (-ρ * FrontierWords.psi * indQ s i) * (spectators d c (e1 i) s * T2)) =
      ρ * (∑ i, (-FrontierWords.psi * indQ s i) * spectators d c (e1 i) s) * T2 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  dsimp only
  rw [h1, h2, h3, h4]
  ring

private theorem specFH_eq0 (c : Fin 0 → ℕ) (s : Fin 0 → Bool) :
    specF_sum c s = (rawRight (specWords 0 c s)).1 ∧
    specH_sum c s = (rawRight (specWords 0 c s)).2.1 := by
  simp [specF_sum, specH_sum, ← spec_other, otherOf, specWords, rawRight, rightOf, momentOf]

private theorem specFH_eq1 (c : Fin 1 → ℕ) (s : Fin 1 → Bool) :
    specF_sum c s = (rawRight (specWords 1 c s)).1 ∧
    specH_sum c s = (rawRight (specWords 1 c s)).2.1 := by
  have hs : s = ![s 0] := by ext i; fin_cases i; rfl
  rw [hs]; generalize s 0 = b0
  cases b0 <;>
  · simp [specF_sum, specH_sum, ← spec_other, otherOf, specWords, rawRight, rightOf,
      momentOf, indQ, e1, e2, e11, Fin.sum_univ_one, List.range_succ]
    try exact ⟨by ring, by ring⟩

private theorem specFH_eq2 (c : Fin 2 → ℕ) (s : Fin 2 → Bool) :
    specF_sum c s = (rawRight (specWords 2 c s)).1 ∧
    specH_sum c s = (rawRight (specWords 2 c s)).2.1 := by
  have hs : s = ![s 0, s 1] := by ext i; fin_cases i <;> rfl
  rw [hs]; generalize s 0 = b0; generalize s 1 = b1
  cases b0 <;> cases b1 <;>
  · simp [specF_sum, specH_sum, ← spec_other, otherOf, specWords, rawRight, rightOf,
      momentOf, indQ, e1, e2, e11, Fin.sum_univ_two, List.range_succ]
    try exact ⟨by ring, by ring⟩

private theorem specFH_eq3 (c : Fin 3 → ℕ) (s : Fin 3 → Bool) :
    specF_sum c s = (rawRight (specWords 3 c s)).1 ∧
    specH_sum c s = (rawRight (specWords 3 c s)).2.1 := by
  have hs : s = ![s 0, s 1, s 2] := by ext i; fin_cases i <;> rfl
  rw [hs]; generalize s 0 = b0; generalize s 1 = b1; generalize s 2 = b2
  cases b0 <;> cases b1 <;> cases b2 <;>
  · simp [specF_sum, specH_sum, ← spec_other, otherOf, specWords, rawRight, rightOf,
      momentOf, indQ, e1, e2, e11, Fin.sum_univ_three, List.range_succ]
    try exact ⟨by ring, by ring⟩

private theorem specFH_eq4 (c : Fin 4 → ℕ) (s : Fin 4 → Bool) :
    specF_sum c s = (rawRight (specWords 4 c s)).1 ∧
    specH_sum c s = (rawRight (specWords 4 c s)).2.1 := by
  have hs : s = ![s 0, s 1, s 2, s 3] := by ext i; fin_cases i <;> rfl
  rw [hs]; generalize s 0 = b0; generalize s 1 = b1; generalize s 2 = b2; generalize s 3 = b3
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
  · simp [specF_sum, specH_sum, ← spec_other, otherOf, specWords, rawRight, rightOf,
      momentOf, indQ, e1, e2, e11, Fin.sum_univ_four, List.range_succ]
    try exact ⟨by ring, by ring⟩

private theorem mask_sumQ {d : ℕ} (F : (Fin d → Bool) → ℚ) :
    (∑ S : Finset (Fin d), F (fun i => decide (i ∈ S))) = ∑ s : Fin d → Bool, F s :=
  Fintype.sum_equiv (maskEquiv d) _ _ fun _ => rfl

private theorem sum_pairsQ {α : Type*} (L : List α) (f g : α → ℚ) :
    (L.flatMap fun z => [f z, g z]).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.sum_append, List.sum_cons, List.sum_nil, List.map_cons, ih]
    ring

private theorem sum_consQ {d : ℕ} (f : (Fin (d + 1) → Bool) → ℚ) :
    (∑ s : Fin (d + 1) → Bool, f s) =
      (∑ s : Fin d → Bool, f (Fin.cons true s)) + ∑ s : Fin d → Bool, f (Fin.cons false s) := by
  have h : (∑ s : Fin (d + 1) → Bool, f s) = ∑ b : Bool, ∑ s : Fin d → Bool, f (Fin.cons b s) := by
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv (Fin.consEquiv (fun _ => Bool)) _ _ (fun _ => rfl)).symm
  rw [h, Fintype.sum_bool]

private theorem split_sumQ {d : ℕ} (P : List ℕ → List ℕ → ℚ) (c : Fin d → ℕ) :
    (∑ s : Fin d → Bool, (-1 : ℚ) ^ (actWords d c s).length * P (actWords d c s) (specWords d c s)) =
      ((splits (List.ofFn c)).map fun z => (-1 : ℚ) ^ z.1.length * P z.1 z.2).sum := by
  induction d generalizing P with
  | zero =>
    rw [Fintype.sum_unique]
    simp [actWords, specWords, splits]
  | succ d ih =>
    have hs : ∀ (n : ℕ) (x : ℚ), (-1 : ℚ) ^ (n + 1) * x = (-1) ^ n * -x := fun n x => by ring
    have hacT (s : Fin d → Bool) : actWords (d + 1) c (Fin.cons true s) = c 0 :: actWords d (fun i => c i.succ) s := by simp [actWords]
    have hspT (s : Fin d → Bool) : specWords (d + 1) c (Fin.cons true s) = specWords d (fun i => c i.succ) s := by simp [specWords]
    have hacF (s : Fin d → Bool) : actWords (d + 1) c (Fin.cons false s) = actWords d (fun i => c i.succ) s := by simp [actWords]
    have hspF (s : Fin d → Bool) : specWords (d + 1) c (Fin.cons false s) = c 0 :: specWords d (fun i => c i.succ) s := by simp [specWords]
    rw [sum_consQ]
    simp only [hacT, hspT, hacF, hspF, List.length_cons, hs]
    rw [List.ofFn_succ, splits, List.map_flatMap]
    simp only [List.map_cons, List.map_nil, List.length_cons, hs]
    rw [sum_pairsQ, ih (fun a b => -P (c 0 :: a) b) (fun i => c i.succ),
      ih (fun a b => P a (c 0 :: b)) (fun i => c i.succ)]

private theorem shortMixedQ_eq_splits {d : ℕ} (H : ℚ) (n : ℕ) (c : Fin d → ℕ)
    (hspec : ∀ s : Fin d → Bool,
      specF_sum c s = (rawRight (specWords d c s)).1 ∧
      specH_sum c s = (rawRight (specWords d c s)).2.1) :
    shortMixedQ H n c =
      ((splits (List.ofFn c)).map fun z => (-1 : ℚ) ^ z.1.length *
        contract (rawRight z.2) (shortLeft H n z.1)).sum := by
  unfold shortMixedQ
  have h1 : ∀ S : Finset (Fin d),
      (-1 : ℚ) ^ S.card * priceH H n c (fun i => decide (i ∈ S)) =
      (-1 : ℚ) ^ (actWords d c (fun i => decide (i ∈ S))).length *
        contract (rawRight (specWords d c (fun i => decide (i ∈ S))))
          (shortLeft H n (actWords d c (fun i => decide (i ∈ S)))) := by
    intro S
    rw [card_act c S, priceH_split]
    obtain ⟨hf, hh⟩ := hspec (fun i => decide (i ∈ S))
    rw [hf, hh]
    unfold contract shortLeft
    ring
  simp_rw [h1]
  rw [mask_sumQ (fun s => (-1 : ℚ) ^ (actWords d c s).length *
      contract (rawRight (specWords d c s)) (shortLeft H n (actWords d c s))),
    split_sumQ (fun a b => contract (rawRight b) (shortLeft H n a)) c]

theorem shortMixedWord_eq_splits (H : ℚ) (n : ℕ) (q : List ℕ) (hq : q.length ≤ 4) :
    FrontierCubature.shortMixedWord H n q =
      ((splits q).map fun z => (-1 : ℚ) ^ z.1.length *
        contract (rawRight z.2) (shortLeft H n z.1)).sum := by
  unfold FrontierCubature.shortMixedWord
  have hof : List.ofFn (fun i : Fin q.length => q.get i) = q := List.ofFn_get q
  match q, hq with
  | [], _ =>
    rw [shortMixedQ_eq_splits H n _ (specFH_eq0 _), hof]
  | [a], _ =>
    rw [shortMixedQ_eq_splits H n _ (specFH_eq1 _), hof]
  | [a, b], _ =>
    rw [shortMixedQ_eq_splits H n _ (specFH_eq2 _), hof]
  | [a, b, c], _ =>
    rw [shortMixedQ_eq_splits H n _ (specFH_eq3 _), hof]
  | [a, b, c, d], _ =>
    rw [shortMixedQ_eq_splits H n _ (specFH_eq4 _), hof]
  | _ :: _ :: _ :: _ :: _ :: _, hq => simp at hq; omega

/-! ### 4. Dead-word vanishing and integer corner evaluation (`cornersP0Int`) -/

private theorem face_p0_shift_ge (c : ℕ) (a : ℚ × ℕ × ℚ) (ha : a ∈ FrontierMixedTable.face (c, 0)) :
    ((c / 2 : ℕ) : ℚ) / 10 ≤ a.1 := by
  simp only [FrontierMixedTable.face, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_map] at ha
  obtain ⟨h, hh, i, _, rfl⟩ := ha
  unfold FrontierMixedTable.ep
  rcases hh with rfl | rfl <;> push_cast <;> linarith

private theorem corners_p0_shift_ge : ∀ (l : List ℕ) (m : ℚ × ℕ × ℚ),
    m ∈ FrontierMixedTable.corners (l.map fun x => (x, 0)) →
    (((l.map (· / 2)).sum : ℕ) : ℚ) / 10 ≤ m.1
  | [], m, hm => by simp [FrontierMixedTable.corners] at hm; subst hm; simp
  | c :: cs, m, hm => by
    simp only [List.map_cons, FrontierMixedTable.corners, List.mem_flatMap, List.mem_map] at hm
    obtain ⟨a, ha, b, hb, rfl⟩ := hm
    have h1 := face_p0_shift_ge c a ha
    have h2 := corners_p0_shift_ge cs b hb
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    linarith

private theorem sum_eq_zero_of_forall_zero {α : Type*} : ∀ (xs : List α) (f : α → ℚ),
    (∀ x ∈ xs, f x = 0) → (xs.map f).sum = 0
  | [], _, _ => rfl
  | x :: xs, f, h => by
    simp only [List.map_cons, List.sum_cons, h x (by simp), zero_add]
    exact sum_eq_zero_of_forall_zero xs f (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem truncH_dead (c : ℕ) (hc : 1 ≤ c) (l : List ℕ) (hl : 5 ≤ (l.map (· / 2)).sum) (j : ℕ) :
    truncH (shortH c) (l.map fun x => (x, 0)) j = 0 := by
  unfold truncH
  apply sum_eq_zero_of_forall_zero
  intro m hm
  have hsh := corners_p0_shift_ge l m hm
  have h5 : (5 : ℚ) / 10 ≤ (((l.map (· / 2)).sum : ℕ) : ℚ) / 10 := by
    have : (5 : ℚ) ≤ ((l.map (· / 2)).sum : ℕ) := by exact_mod_cast hl
    linarith
  have hc1 : (1 : ℚ) ≤ (c : ℚ) := by exact_mod_cast hc
  have hcut : shortH c ≤ 4 / 10 := by unfold shortH; linarith
  have hnot : ¬ (m.1 ≤ shortH c) := by linarith
  simp [hnot]

def chDen (c : ℕ) : ℤ := if c % 2 = 0 then 1 else 3 * (2 * (c / 2) + 1)

private theorem chDen_pos (c : ℕ) : 0 < chDen c := by
  unfold chDen; split_ifs <;> omega

def wordDen (l : List ℕ) : ℤ := (l.map chDen).prod

private theorem wordDen_pos : ∀ l : List ℕ, 0 < wordDen l
  | [] => by simp [wordDen]
  | c :: cs => by
    simp only [wordDen, List.map_cons, List.prod_cons]
    exact mul_pos (chDen_pos c) (wordDen_pos cs)

def faceP0Int (c : ℕ) : List (ℕ × ℕ × ℤ) :=
  [0, 1].flatMap fun h =>
    let s := c / 2 + h
    let sgn : ℤ := if h = 0 then 1 else -1
    let v0 : ℤ := if c % 2 = 0 then 1 else 3 * (2 * (c / 2) + 1) * (h : ℤ) - (3 * (c / 2) + 2)
    let v1 : ℤ := if c % 2 = 0 then 0 else 10 * chDen c
    [(s, 0, sgn * v0), (s, 1, sgn * v1)]

private theorem faceP0Int_all :
    (List.range 20).all (fun c =>
      decide (FrontierMixedTable.face (c, 0) =
        (faceP0Int c).map fun a => ((a.1 : ℚ) / 10, a.2.1, (a.2.2 : ℚ) / (chDen c : ℚ)))) = true := by
  decide +kernel

private theorem faceP0Int_eq (c : ℕ) (hc : c < 20) :
    FrontierMixedTable.face (c, 0) =
      (faceP0Int c).map fun a => ((a.1 : ℚ) / 10, a.2.1, (a.2.2 : ℚ) / (chDen c : ℚ)) :=
  of_decide_eq_true (List.all_eq_true.mp faceP0Int_all c (List.mem_range.mpr hc))

def cornersP0Int : List ℕ → List (ℕ × ℕ × ℤ)
  | [] => [(0, 0, 1)]
  | c :: cs =>
    (faceP0Int c).flatMap fun a =>
      (cornersP0Int cs).map fun b =>
        (a.1 + b.1, a.2.1 + 1 + b.2.1, a.2.2 * b.2.2)

private theorem cornersP0Int_eq : ∀ (l : List ℕ), (∀ c ∈ l, c < 20) →
    FrontierMixedTable.corners (l.map fun c => (c, 0)) =
      (cornersP0Int l).map fun m => ((m.1 : ℚ) / 10, m.2.1, (m.2.2 : ℚ) / (wordDen l : ℚ))
  | [], _ => by simp [FrontierMixedTable.corners, cornersP0Int, wordDen]
  | c :: cs, h => by
    have hc : c < 20 := h c (by simp)
    have hcs : ∀ x ∈ cs, x < 20 := fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, FrontierMixedTable.corners, cornersP0Int,
      faceP0Int_eq c hc, cornersP0Int_eq cs hcs, wordDen, List.prod_cons,
      List.flatMap_map, List.map_flatMap, List.map_map]
    refine List.flatMap_congr fun a _ => List.map_congr_left fun b _ => ?_
    simp only [Function.comp_apply]
    refine Prod.ext (by push_cast; ring) (Prod.ext rfl (by push_cast; ring))

private theorem faceP0Int_deg (c : ℕ) : ∀ a ∈ faceP0Int c, a.2.1 ≤ 1 := by
  intro a ha
  simp only [faceP0Int, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with (rfl | rfl) | (rfl | rfl) <;> simp

private theorem cornersP0Int_deg : ∀ (l : List ℕ) (m : ℕ × ℕ × ℤ),
    m ∈ cornersP0Int l → m.2.1 ≤ 2 * l.length
  | [], m, hm => by simp [cornersP0Int] at hm; subst hm; simp
  | c :: cs, m, hm => by
    simp only [cornersP0Int, List.mem_flatMap, List.mem_map] at hm
    obtain ⟨a, ha, b, hb, rfl⟩ := hm
    have h1 := faceP0Int_deg c a ha
    have h2 := cornersP0Int_deg cs b hb
    simp only [List.length_cons]
    omega

def truncNumTerm (bCut j : ℕ) (m : ℕ × ℕ × ℤ) : ℤ :=
  if m.1 ≤ bCut then
    m.2.2 * (j.factorial : ℤ) * ((bCut - m.1 : ℕ) : ℤ) ^ (j + m.2.1) *
      (10 : ℤ) ^ (8 - m.2.1) * (((j + 8).factorial / (j + m.2.1).factorial : ℕ) : ℤ)
  else 0

private theorem list_sum_div_const (xs : List ℚ) (D : ℚ) :
    (xs.map fun x => x / D).sum = xs.sum / D := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.map_cons, List.sum_cons, List.sum_cons, ih, add_div]

private theorem truncNum_spec (bCut : ℕ) (hb : 1 ≤ bCut) (j : ℕ) (l : List ℕ)
    (hlen : l.length ≤ 4) (h20 : ∀ c ∈ l, c < 20) :
    let D : ℤ := wordDen l * (bCut : ℤ) ^ j * (10 : ℤ) ^ 8 * ((j + 8).factorial : ℤ)
    (((cornersP0Int l).map (truncNumTerm bCut j)).sum : ℚ) =
      (D : ℚ) * truncH ((bCut : ℚ) / 10) (l.map fun x => (x, 0)) j := by
  intro D
  have hwd0 : (wordDen l : ℚ) ≠ 0 := by exact_mod_cast (wordDen_pos l).ne'
  have hb0 : (bCut : ℚ) ≠ 0 := by exact_mod_cast (show bCut ≠ 0 by omega)
  have hbj0 : (bCut : ℚ) ^ j ≠ 0 := pow_ne_zero j hb0
  have hf80 : ((j + 8).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero (j + 8))
  have hD0 : (D : ℚ) ≠ 0 := by
    dsimp only [D]; push_cast
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hwd0 hbj0) (by norm_num)) hf80
  unfold truncH
  rw [cornersP0Int_eq l h20, List.map_map]
  have hterm : ∀ m ∈ cornersP0Int l,
      (if (m.1 : ℚ) / 10 ≤ (bCut : ℚ) / 10 then
        ((m.2.2 : ℚ) / (wordDen l : ℚ)) * (j.factorial : ℚ) *
          ((bCut : ℚ) / 10 - (m.1 : ℚ) / 10) ^ (j + m.2.1) /
          (((j + m.2.1).factorial : ℚ) * ((bCut : ℚ) / 10) ^ j)
      else 0) = ((truncNumTerm bCut j m : ℤ) : ℚ) / (D : ℚ) := by
    intro m hm
    have hdeg : m.2.1 ≤ 8 := le_trans (cornersP0Int_deg l m hm) (by omega)
    have hiff : ((m.1 : ℚ) / 10 ≤ (bCut : ℚ) / 10) ↔ m.1 ≤ bCut := by
      constructor <;> intro h
      · have h' : (m.1 : ℚ) ≤ (bCut : ℚ) := by linarith
        exact_mod_cast h'
      · have h' : (m.1 : ℚ) ≤ (bCut : ℚ) := by exact_mod_cast h
        linarith
    by_cases hle : m.1 ≤ bCut
    · rw [if_pos (hiff.mpr hle)]
      have hsub : (bCut : ℚ) / 10 - (m.1 : ℚ) / 10 = ((bCut - m.1 : ℕ) : ℚ) / 10 := by
        rw [Nat.cast_sub hle]; ring
      have hfact_dvd : (j + m.2.1).factorial ∣ (j + 8).factorial :=
        Nat.factorial_dvd_factorial (by omega)
      have hfact : ((j + m.2.1).factorial : ℚ) * (((j + 8).factorial / (j + m.2.1).factorial : ℕ) : ℚ) =
          ((j + 8).factorial : ℚ) := by
        exact_mod_cast Nat.mul_div_cancel' hfact_dvd
      have h10 : ((10 : ℚ) ^ 8 : ℚ) = (10 : ℚ) ^ m.2.1 * (10 : ℚ) ^ (8 - m.2.1) := by
        rw [← pow_add, Nat.add_sub_of_le hdeg]
      have h10j : (10 : ℚ) ^ (j + m.2.1) = (10 : ℚ) ^ j * (10 : ℚ) ^ m.2.1 := pow_add 10 j m.2.1
      have hfm0 : ((j + m.2.1).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
      have hq0 : (((j + 8).factorial / (j + m.2.1).factorial : ℕ) : ℚ) ≠ 0 :=
        fun h0 => hf80 (by rw [← hfact, h0, mul_zero])
      have hnum_cast : ((truncNumTerm bCut j m : ℤ) : ℚ) =
          (m.2.2 : ℚ) * (j.factorial : ℚ) * ((bCut - m.1 : ℕ) : ℚ) ^ (j + m.2.1) *
            (10 : ℚ) ^ (8 - m.2.1) * (((j + 8).factorial / (j + m.2.1).factorial : ℕ) : ℚ) := by
        unfold truncNumTerm
        rw [if_pos hle]
        simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
      have hD_cast : (D : ℚ) = (wordDen l : ℚ) * (bCut : ℚ) ^ j * (10 : ℚ) ^ 8 * ((j + 8).factorial : ℚ) := by
        dsimp only [D]
        simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
      rw [hsub, hnum_cast, hD_cast, div_pow, div_pow, h10, h10j, ← hfact]
      field_simp
      try ring
    · rw [if_neg (mt hiff.mp hle)]
      unfold truncNumTerm
      rw [if_neg hle]; simp
  have hmap : List.map ((fun a : ℚ × ℕ × ℚ =>
      if a.1 ≤ (bCut : ℚ) / 10 then
        a.2.2 * (j.factorial : ℚ) * ((bCut : ℚ) / 10 - a.1) ^ (j + a.2.1) /
          (((j + a.2.1).factorial : ℚ) * ((bCut : ℚ) / 10) ^ j)
      else 0) ∘ fun m : ℕ × ℕ × ℤ => ((m.1 : ℚ) / 10, m.2.1, (m.2.2 : ℚ) / (wordDen l : ℚ)))
      (cornersP0Int l) =
      ((cornersP0Int l).map (fun m => ((truncNumTerm bCut j m : ℤ) : ℚ))).map (fun x => x / (D : ℚ)) := by
    rw [List.map_map]
    exact List.map_congr_left hterm
  have hsum_cast : ((cornersP0Int l).map (fun m => ((truncNumTerm bCut j m : ℤ) : ℚ))).sum =
      (((cornersP0Int l).map (truncNumTerm bCut j)).sum : ℚ) := by
    rw [Int.cast_list_sum, List.map_map]
    rfl
  rw [hmap, list_sum_div_const, hsum_cast, mul_div_cancel₀ _ hD0]

private theorem aliveWord4_lt20_all :
    (List.range 214).all (fun s => (aliveWord4 s).all (fun c => decide (c < 20))) = true := by
  decide +kernel

private theorem aliveWord4_lt20 (s : ℕ) (hs : s < 214) : ∀ c ∈ aliveWord4 s, c < 20 := by
  intro c hc
  have h1 := List.all_eq_true.mp aliveWord4_lt20_all s (List.mem_range.mpr hs)
  exact of_decide_eq_true (List.all_eq_true.mp h1 c hc)

def chDenNat (c : ℕ) : ℕ :=
  if Nat.beq (Nat.mod c 2) 0 then 1 else Nat.mul 3 (Nat.add (Nat.mul 2 (Nat.div c 2)) 1)

private theorem chDenNat_eq (c : ℕ) : (chDenNat c : ℤ) = chDen c := by
  unfold chDenNat chDen
  by_cases h : c % 2 = 0
  · have hb : Nat.beq (Nat.mod c 2) 0 = true := Nat.beq_eq.mpr h
    simp only [hb, h, ite_true]; rfl
  · have hb : Nat.beq (Nat.mod c 2) 0 = false := Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp h)
    simp only [hb, h, Bool.false_eq_true, ite_false]
    change ((3 * (2 * (c / 2) + 1) : ℕ) : ℤ) = 3 * (2 * ((c / 2 : ℕ) : ℤ) + 1)
    push_cast; ring

def prodNat : List ℕ → ℕ
  | [] => 1
  | x :: xs => Nat.mul x (prodNat xs)

private theorem prodNat_chDen_eq : ∀ l : List ℕ, ((prodNat (l.map chDenNat) : ℕ) : ℤ) = wordDen l
  | [] => rfl
  | c :: cs => by
    simp only [List.map_cons, prodNat, wordDen, List.prod_cons]
    change ((chDenNat c * prodNat (cs.map chDenNat) : ℕ) : ℤ) = chDen c * wordDen cs
    rw [Nat.cast_mul, chDenNat_eq, prodNat_chDen_eq cs]

def faceP0IntFast (c : ℕ) : List (ℕ × ℕ × ℤ) :=
  let b := Nat.div c 2
  let d := chDenNat c
  let ev := Nat.beq (Nat.mod c 2) 0
  let v0_0 : ℤ := if ev then .ofNat 1 else Int.negOfNat (Nat.add (Nat.mul 3 b) 2)
  let v0_1 : ℤ := if ev then .ofNat 1 else .ofNat (Nat.sub (Nat.mul 3 (Nat.add (Nat.mul 2 b) 1)) (Nat.add (Nat.mul 3 b) 2))
  let v1 : ℤ := if ev then .ofNat 0 else .ofNat (Nat.mul 10 d)
  [(b, 0, v0_0), (b, 1, v1), (Nat.succ b, 0, Int.neg v0_1), (Nat.succ b, 1, Int.neg v1)]

private theorem faceP0IntFast_all :
    (List.range 20).all (fun c => decide (faceP0IntFast c = faceP0Int c)) = true := by
  decide +kernel

private theorem faceP0IntFast_eq (c : ℕ) (hc : c < 20) : faceP0IntFast c = faceP0Int c :=
  of_decide_eq_true (List.all_eq_true.mp faceP0IntFast_all c (List.mem_range.mpr hc))

def cornersP0IntFast : List ℕ → List (ℕ × ℕ × ℤ)
  | [] => [(0, 0, .ofNat 1)]
  | c :: cs =>
    let fcs := faceP0IntFast c
    let rcs := cornersP0IntFast cs
    fcs.flatMap fun a =>
      rcs.map fun b =>
        (Nat.add a.1 b.1, Nat.add (Nat.succ a.2.1) b.2.1, Int.mul a.2.2 b.2.2)

private theorem cornersP0IntFast_eq : ∀ (l : List ℕ), (∀ c ∈ l, c < 20) →
    cornersP0IntFast l = cornersP0Int l
  | [], _ => rfl
  | c :: cs, h => by
    simp only [cornersP0IntFast, cornersP0Int, faceP0IntFast_eq c (h c (by simp)),
      cornersP0IntFast_eq cs (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    refine List.flatMap_congr fun a _ => List.map_congr_left fun b _ => ?_
    refine Prod.ext rfl (Prod.ext (by change a.2.1 + 1 + b.2.1 = _; rfl) rfl)

def factFast : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.mul (Nat.succ n) (factFast n)

private theorem factFast_eq : ∀ n : ℕ, factFast n = n.factorial
  | 0 => rfl
  | n + 1 => by
    simp only [factFast, Nat.factorial_succ, factFast_eq n]
    rfl

def btreeGetFast {α : Type} : BTree α → ℕ → α
  | .leaf v, _ => v
  | .node l r, k =>
    if Nat.beq (Nat.mod k 2) 0 then btreeGetFast l (Nat.div k 2)
    else btreeGetFast r (Nat.div k 2)

private theorem btreeGetFast_eq {α : Type} : ∀ (t : BTree α) (k : ℕ), btreeGetFast t k = BTree.get t k
  | .leaf _, _ => rfl
  | .node l r, k => by
    unfold btreeGetFast BTree.get
    change (if Nat.beq (k % 2) 0 then btreeGetFast l (k / 2) else btreeGetFast r (k / 2)) = _
    by_cases h : k % 2 = 0
    · simp [Nat.beq_eq.mpr h, h, btreeGetFast_eq l (k / 2)]
    · simp [Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp h), h, btreeGetFast_eq r (k / 2)]

def truncNumTermFast (bCut j factJ factJ8 : ℕ) (m : ℕ × ℕ × ℤ) : ℤ :=
  if Nat.ble m.1 bCut then
    let mult : ℕ := Nat.mul (Nat.mul (Nat.mul factJ
      (Nat.pow (Nat.sub bCut m.1) (Nat.add j m.2.1)))
      (Nat.pow 10 (Nat.sub 8 m.2.1)))
      (Nat.div factJ8 (factFast (Nat.add j m.2.1)))
    Int.mul m.2.2 (.ofNat mult)
  else .ofNat 0

private theorem truncNumTermFast_eq (bCut j : ℕ) (m : ℕ × ℕ × ℤ) :
    truncNumTermFast bCut j (factFast j) (factFast (Nat.add j 8)) m = truncNumTerm bCut j m := by
  unfold truncNumTermFast truncNumTerm
  simp only [factFast_eq]
  by_cases h : m.1 ≤ bCut
  · have hb : Nat.ble m.1 bCut = true := Nat.ble_eq.mpr h
    simp only [hb, h, ite_true]
    change m.2.2 * (((j.factorial * (bCut - m.1) ^ (j + m.2.1) * 10 ^ (8 - m.2.1) *
      ((j + 8).factorial / (j + m.2.1).factorial)) : ℕ) : ℤ) = _
    push_cast; ring
  · have hb : Nat.ble m.1 bCut = false := Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp h)
    simp only [hb, h, Bool.false_eq_true, ite_false]; rfl

def sumListZ : List ℤ → ℤ
  | [] => .ofNat 0
  | x :: xs => Int.add x (sumListZ xs)

private theorem sumListZ_eq : ∀ xs : List ℤ, sumListZ xs = xs.sum
  | [] => rfl
  | x :: xs => by
    change x + sumListZ xs = (x :: xs).sum
    rw [List.sum_cons, sumListZ_eq xs]

private def strictCorner (m : ℕ × ℕ × ℤ) : StrictH (ℕ × ℕ × ℤ) :=
  match forceNatH m.1, forceNatH m.2.1, forceIntH m.2.2 with
  | .val a, .val b, .val v => .val (a, b, v)
  | _, _, _ => .dummy

private theorem strictCorner_eq (m : ℕ × ℕ × ℤ) : strictCorner m = .val m := by
  rcases m with ⟨a, b, v⟩
  simp [strictCorner, forceNatH_eq, forceIntH_eq]

def checkTruncShortWord (bCut : ℕ) (tden : ℤ) (l : List ℕ) (r : Array ℤ) : Bool :=
  Nat.beq r.size 7 &&
  match strictList4 strictCorner (cornersP0IntFast l) with
  | .val cs =>
    let wdNat : ℕ := prodNat (l.map chDenNat)
    (List.range 7).all fun jIdx =>
      let j := Nat.succ jIdx
      let factJ := factFast j
      let factJ8 := factFast (Nat.add j 8)
      let dNat : ℕ := Nat.mul (Nat.mul (Nat.mul wdNat (Nat.pow bCut j)) 100000000) factJ8
      let num : ℤ := sumListZ (cs.map (truncNumTermFast bCut j factJ factJ8))
      eqIntH (Int.mul (.ofNat dNat) (item r jIdx)) (Int.mul tden num)
  | .dummy => false

private def forceArrInt4 (a : Array ℤ) : StrictH (Array ℤ) :=
  match strictList4 forceIntH a.toList with
  | .val xs => .val (Array.mk xs)
  | .dummy => .dummy

private theorem forceArrInt4_eq (a : Array ℤ) : forceArrInt4 a = .val a := by
  cases a
  simp [forceArrInt4, strictList4_eq _ forceIntH_eq]

private theorem get_ofList_row (tab : FortyBoxArray.Rows) (d k : ℕ) (hk : k < 2 ^ d) :
    BTree.get (BTree.ofList #[] d tab.toList) k = row tab k := by
  rw [BTree.get_ofList #[] d tab.toList k hk]
  simp [row, Array.getElem?_toList]

def checkTruncShortAll (bCut : ℕ) (tden : ℤ) (tabT : FortyBoxArray.Rows) : Bool :=
  Nat.beq tabT.size 214 &&
  match strictTree4 (strictList4 forceNatH) (mkCacheTree4 ()),
        strictTree4 forceNatH (mkAliveIdxs4 ()),
        strictTree4 forceArrInt4 (BTree.ofList #[] 8 tabT.toList) with
  | .val cacheT', .val aliveT', .val tabTT' =>
    (List.range 214).all fun s =>
      checkTruncShortWord bCut tden (btreeGetFast cacheT' (btreeGetFast aliveT' s)) (btreeGetFast tabTT' s)
  | _, _, _ => false

theorem truncShort_of_check (bCut : ℕ) (hb : 1 ≤ bCut) (tden : ℤ) (tabT : FortyBoxArray.Rows)
    (hok : checkTruncShortAll bCut tden tabT = true) (s : ℕ) (hs : s < 214) (jIdx : ℕ) (hj : jIdx < 7) :
    ((item (row tabT s) jIdx : ℤ) : ℚ) =
      (tden : ℚ) * truncH ((bCut : ℚ) / 10) ((aliveWord4 s).map fun x => (x, 0)) (jIdx + 1) := by
  simp only [checkTruncShortAll, strictTree4_eq _ (strictList4_eq _ forceNatH_eq),
    strictTree4_eq _ forceNatH_eq, strictTree4_eq _ forceArrInt4_eq, btreeGetFast_eq,
    Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at hok
  have hs1 := hok.2 s (List.mem_range.mpr hs)
  rw [aliveTree4_lookup s hs, get_ofList_row tabT 8 s (by omega)] at hs1
  simp only [checkTruncShortWord, strictList4_eq _ strictCorner_eq, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at hs1
  have hj1 := eqIntH_eq (hs1.2 jIdx (List.mem_range.mpr hj))
  set l := aliveWord4 s
  set j := jIdx + 1
  set D : ℤ := wordDen l * (bCut : ℤ) ^ j * (10 : ℤ) ^ 8 * ((j + 8).factorial : ℤ)
  have hdNat_eq : (.ofNat (Nat.mul (Nat.mul (Nat.mul (prodNat (l.map chDenNat)) (Nat.pow bCut (Nat.succ jIdx))) 100000000)
      (factFast (Nat.add (Nat.succ jIdx) 8))) : ℤ) = D := by
    rw [factFast_eq]
    change (((prodNat (l.map chDenNat) * bCut ^ j * 100000000 * (j + 8).factorial : ℕ) : ℤ)) = D
    simp only [Nat.cast_mul, Nat.cast_pow, prodNat_chDen_eq, D]
    norm_num
  have hnum_eq : sumListZ ((cornersP0IntFast l).map (truncNumTermFast bCut (Nat.succ jIdx)
      (factFast (Nat.succ jIdx)) (factFast (Nat.add (Nat.succ jIdx) 8)))) =
      ((cornersP0Int l).map (truncNumTerm bCut j)).sum := by
    rw [sumListZ_eq, cornersP0IntFast_eq l (aliveWord4_lt20 s hs)]
    congr 1
    exact List.map_congr_left fun m _ => truncNumTermFast_eq bCut j m
  change Int.mul _ (item (row tabT s) jIdx) = Int.mul tden _ at hj1
  rw [hdNat_eq, hnum_eq] at hj1
  have hcast : (D : ℚ) * (item (row tabT s) jIdx : ℚ) =
      (tden : ℚ) * (((cornersP0Int l).map (truncNumTerm bCut j)).sum : ℚ) := by
    have h0 := congrArg (Int.cast : ℤ → ℚ) hj1
    simpa only [show ∀ a b : ℤ, Int.mul a b = a * b from fun _ _ => rfl, Int.cast_mul] using h0
  have hlen : l.length ≤ 4 := FrontierWords.length_le4 (aliveWord4_mem s hs)
  have hspec := truncNum_spec bCut hb j l hlen (aliveWord4_lt20 s hs)
  dsimp only at hspec
  rw [hspec] at hcast
  have hwd0 : (wordDen l : ℚ) ≠ 0 := by exact_mod_cast (wordDen_pos l).ne'
  have hb0 : (bCut : ℚ) ≠ 0 := by exact_mod_cast (show bCut ≠ 0 by omega)
  have hf80 : ((j + 8).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
  have hD0 : (D : ℚ) ≠ 0 := by
    dsimp only [D]; push_cast
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hwd0 (pow_ne_zero j hb0)) (by norm_num)) hf80
  have hlin : (D : ℚ) * (item (row tabT s) jIdx : ℚ) =
      (D : ℚ) * ((tden : ℚ) * truncH ((bCut : ℚ) / 10) (l.map fun x => (x, 0)) j) := by
    dsimp only [D] at hcast ⊢
    linear_combination hcast
  exact mul_left_cancel₀ hD0 hlin

/-! ### 5. Fast `6 x 580` `cBenInl` Table Verifier -/

def rhoNum (c : ℕ) : ℤ := 99999999 * ((5 - c : ℕ) : ℤ)
def rhoDen (n : ℕ) : ℤ := 1000000000 * ((n + 2 : ℕ) : ℤ)

private theorem rho_eq (c : ℕ) (hc : c ≤ 4) (n : ℕ) :
    FrontierWords.psi * shortH c / (((n + 1 : ℕ) : ℚ) + 1) =
      (rhoNum c : ℚ) / (rhoDen n : ℚ) := by
  have hb : ((5 - c : ℕ) : ℚ) = 5 - (c : ℚ) := Nat.cast_sub (by omega)
  unfold FrontierWords.psi shortH rhoNum rhoDen
  push_cast
  rw [hb]
  field_simp
  ring

def evalSplitsShortFast (rNum rDen : ℤ) (trT : BTree (ℤ × ℤ)) (rightT : BTree (ℤ × ℤ × ℤ)) : List ℤ → ℤ
  | sgn :: sl :: v :: xs =>
    let rest := evalSplitsShortFast rNum rDen trT rightT xs
    match sl with
    | .negSucc _ => rest
    | .ofNat slNat =>
      let (t1, t2) := btreeGetFast trT slNat
      let (rv0, rv1, _) := btreeGetFast rightT v.toNat
      Int.add (Int.mul sgn (Int.add (Int.mul (Int.mul rDen rv0) t1) (Int.mul (Int.mul rNum rv1) t2))) rest
  | _ => .ofNat 0

def checkShortCols (dComb denCb rNum rDen : ℤ) (trT : BTree (ℤ × ℤ)) (rightT : BTree (ℤ × ℤ × ℤ)) :
    List ℤ → List (List ℤ) → Bool
  | [], [] => true
  | cv :: cvs, sp :: sps =>
    eqIntH (Int.mul dComb cv) (Int.mul denCb (evalSplitsShortFast rNum rDen trT rightT sp)) &&
      checkShortCols dComb denCb rNum rDen trT rightT cvs sps
  | _, _ => false

private theorem checkShortCols_get (dComb denCb rNum rDen : ℤ) (trT : BTree (ℤ × ℤ)) (rightT : BTree (ℤ × ℤ × ℤ)) :
    ∀ (cvs : List ℤ) (sps : List (List ℤ)) (k : ℕ),
      checkShortCols dComb denCb rNum rDen trT rightT cvs sps = true → k < sps.length →
      dComb * (cvs[k]?).getD 0 = denCb * evalSplitsShortFast rNum rDen trT rightT ((sps[k]?).getD [])
  | [], [], _, _, hk => by simp at hk
  | [], _ :: _, _, h, _ => by simp [checkShortCols] at h
  | _ :: _, [], _, h, _ => by simp [checkShortCols] at h
  | cv :: _, sp :: _, 0, h, _ => by
    simp only [checkShortCols, Bool.and_eq_true, List.getElem?_cons_zero, Option.getD_some] at h ⊢
    exact eqIntH_eq h.1
  | _ :: cvs, _ :: sps, k + 1, h, hk => by
    simp only [checkShortCols, Bool.and_eq_true] at h
    exact checkShortCols_get dComb denCb rNum rDen trT rightT cvs sps k h.2 (by simp at hk; omega)

def checkCbenInlGrade (c : ℕ) (tden denCb : ℤ) (tabT tabC : FortyBoxArray.Rows) : Bool :=
  Nat.beq tabC.size 6 &&
  match strictTree4 strictZ3 (mkRightTree4 ()),
        strictList4 (strictList4 forceIntH) (splitTableLit4.toList.map Array.toList),
        strictTree4 forceArrInt4 (BTree.ofList #[] 8 tabT.toList),
        strictTree4 forceArrInt4 (BTree.ofList #[] 3 tabC.toList) with
  | .val rightT', .val spRows', .val tabTT', .val tabCT' =>
    (List.range 6).all fun n =>
      let cRow := btreeGetFast tabCT' n
      let trT := BTree.ofList (.ofNat 0, .ofNat 0) 8
        ((List.range 214).map fun s => (item (btreeGetFast tabTT' s) n, item (btreeGetFast tabTT' s) (Nat.succ n)))
      match strictTree4 strictZ2 trT with
      | .val trT' =>
        let rNum := rhoNum c
        let rDen := rhoDen n
        let dComb := Int.mul (Int.mul rden4_right tden) rDen
        Nat.beq cRow.size 580 && checkShortCols dComb denCb rNum rDen trT' rightT' cRow.toList spRows'
      | .dummy => false
  | _, _, _, _ => false

private theorem evalSplitsShortFast_rat (c : ℕ) (hc1 : 1 ≤ c) (hc4 : c ≤ 4) (tden : ℤ)
    (tabT : FortyBoxArray.Rows)
    (hh : shortH c = ((5 - c : ℕ) : ℚ) / 10)
    (htr : checkTruncShortAll (5 - c) tden tabT = true)
    (n : ℕ) (hn : n < 6) (ss : List (List ℕ × List ℕ)) :
    let trT := BTree.ofList (0, 0) 8 ((List.range 214).map fun s => (item (row tabT s) n, item (row tabT s) (n + 1)))
    ∀ xs : List ℤ, checkSplitList4 xs ss = true →
      ((evalSplitsShortFast (rhoNum c) (rhoDen n) trT (mkRightTree4 ()) xs : ℤ) : ℚ) =
        (rden4_right : ℚ) * (tden : ℚ) * (rhoDen n : ℚ) *
          (ss.map fun s => (-1 : ℚ) ^ s.1.length *
            contract (rawRight s.2) (shortLeft (shortH c) n s.1)).sum := by
  intro trT
  induction ss with
  | nil =>
    intro xs hchk
    rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨d, xs⟩⟩⟩ <;> simp [checkSplitList4, evalSplitsShortFast] at hchk ⊢
  | cons p ss ih =>
    rcases p with ⟨l, r⟩
    intro xs hchk
    rcases xs with _ | ⟨sgn, _ | ⟨sl, _ | ⟨v, xs⟩⟩⟩
    · simp [checkSplitList4] at hchk
    · simp [checkSplitList4] at hchk
    · simp [checkSplitList4] at hchk
    · simp only [checkSplitList4, Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨hsgn, _, hvlt, hvr, hsl⟩, hrest⟩ := hchk
      have ih_eq := ih xs hrest
      simp only [evalSplitsShortFast, btreeGetFast_eq, List.map_cons, List.sum_cons, mul_add]
      cases sl with
      | negSucc m =>
        have hneg : Int.negSucc m < 0 := Int.negSucc_lt_zero m
        rw [if_pos hneg] at hsl
        dsimp only
        generalize (ss.map fun s => (-1 : ℚ) ^ s.1.length *
          contract (rawRight s.2) (shortLeft (shortH c) n s.1)).sum = restSum at ih_eq ⊢
        rw [ih_eq]
        unfold shortLeft contract
        rw [truncH_dead c hc1 l hsl (n + 1), truncH_dead c hc1 l hsl (n + 1 + 1)]
        ring
      | ofNat slNat =>
        have hneg : ¬ ((Int.ofNat slNat : ℤ) < 0) := Int.not_lt.mpr (Int.ofNat_nonneg slNat)
        rw [if_neg hneg] at hsl
        change slNat < 214 ∧ aliveWord4 slNat = l at hsl
        dsimp only
        obtain ⟨hsllt, halive⟩ := hsl
        have hr := right4_spec ⟨v.toNat, hvlt⟩
        have hveq : FrontierWords.indexedWord4 ⟨v.toNat, hvlt⟩ = r :=
          (Frontier580WordCache.entry ⟨v.toNat, hvlt⟩).symm.trans hvr
        rw [hveq] at hr
        have hrt := rightTree4_lookup v.toNat hvlt
        have htr_lk : BTree.get trT slNat = (item (row tabT slNat) n, item (row tabT slNat) (n + 1)) := by
          have h8 : slNat < 2 ^ 8 := by omega
          have h214 : slNat < (List.range 214).length := by simp [hsllt]
          dsimp only [trT]
          rw [BTree.get_ofList _ 8 _ slNat h8, List.getElem?_map, List.getElem?_eq_getElem h214,
              List.getElem_range, Option.map_some, Option.getD_some]
        have ht1 := truncShort_of_check (5 - c) (by omega) tden tabT htr slNat hsllt n (by omega)
        have ht2 := truncShort_of_check (5 - c) (by omega) tden tabT htr slNat hsllt (n + 1) (by omega)
        rw [← hh, halive] at ht1 ht2
        rw [hrt, htr_lk]
        dsimp only
        change ((sgn * ((rhoDen n * r0_4 v.toNat) * item (row tabT slNat) n +
          (rhoNum c * r1_4 v.toNat) * item (row tabT slNat) (n + 1)) +
          evalSplitsShortFast (rhoNum c) (rhoDen n) trT (mkRightTree4 ()) xs : ℤ) : ℚ) = _
        generalize (ss.map fun s => (-1 : ℚ) ^ s.1.length *
          contract (rawRight s.2) (shortLeft (shortH c) n s.1)).sum = restSum at ih_eq ⊢
        push_cast
        rw [ih_eq, hsgn, hr.1, hr.2.1, ht1, ht2]
        unfold contract shortLeft
        rw [rho_eq c hc4 n]
        have hrd0 : (rhoDen n : ℚ) ≠ 0 := by unfold rhoDen; push_cast; positivity
        field_simp
        ring

theorem cBenInl_of_check (c : ℕ) (hc1 : 1 ≤ c) (hc4 : c ≤ 4)
    (tden : ℤ) (htden : 0 < tden) (denCb : ℤ)
    (tabT tabC : FortyBoxArray.Rows)
    (hh : shortH c = ((5 - c : ℕ) : ℚ) / 10)
    (htr : checkTruncShortAll (5 - c) tden tabT = true)
    (hcb : checkCbenInlGrade c tden denCb tabT tabC = true)
    (j : Fin 6) (k : N4) :
    ((FortyBoxArray.read tabC j k : ℤ) : ℚ) =
      (denCb : ℚ) * FrontierCubature.shortMixedWord (shortH c) j.val (FrontierWords.indexedWord4 k) := by
  simp only [checkCbenInlGrade, strictTree4_eq _ strictZ3_eq,
    strictList4_eq _ (strictList4_eq _ forceIntH_eq),
    strictTree4_eq _ forceArrInt4_eq,
    strictTree4_eq _ strictZ2_eq, btreeGetFast_eq, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at hcb
  have hj_full := hcb.2 j.val (List.mem_range.mpr j.isLt)
  have htrT_eq : ((List.range 214).map fun s =>
      (item (BTree.get (BTree.ofList #[] 8 tabT.toList) s) j.val,
       item (BTree.get (BTree.ofList #[] 8 tabT.toList) s) (j.val + 1))) =
      ((List.range 214).map fun s => (item (row tabT s) j.val, item (row tabT s) (j.val + 1))) := by
    apply List.map_congr_left
    intro s hs
    have hs214 : s < 214 := List.mem_range.mp hs
    rw [get_ofList_row tabT 8 s (by omega)]
  rw [get_ofList_row tabC 3 j.val (by have := j.isLt; omega), htrT_eq] at hj_full
  have hj_row := hj_full.2
  have hk_sp : k.val < (splitTableLit4.toList.map Array.toList).length := by
    simp [splitTable4_size, k.isLt]
  have hcell := checkShortCols_get (rden4_right * tden * rhoDen j.val) denCb (rhoNum c) (rhoDen j.val)
    _ (mkRightTree4 ()) (row tabC j.val).toList (splitTableLit4.toList.map Array.toList) k.val hj_row hk_sp
  have hja : k.val < (row tabC j.val).size := by
    rw [hj_full.1]; exact k.isLt
  have hread : FortyBoxArray.read tabC j k = ((row tabC j.val).toList[k.val]?).getD 0 := by
    change item (row tabC j.val) k.val = _
    simp [item, Array.getElem?_toList]
  have hsp_row : ((splitTableLit4.toList.map Array.toList)[k.val]?).getD [] = (row splitTableLit4 k.val).toList := by
    simp only [List.getElem?_map, row, Array.getElem?_toList]
    cases splitTableLit4[k.val]? <;> rfl
  rw [← hread, hsp_row] at hcell
  have hcast : (((rden4_right * tden * rhoDen j.val) * FortyBoxArray.read tabC j k : ℤ) : ℚ) =
      ((denCb * evalSplitsShortFast (rhoNum c) (rhoDen j.val)
          (BTree.ofList (0, 0) 8 ((List.range 214).map fun s => (item (row tabT s) j.val, item (row tabT s) (j.val + 1))))
          (mkRightTree4 ()) (row splitTableLit4 k.val).toList : ℤ) : ℚ) :=
    congrArg Int.cast hcell
  push_cast at hcast
  have hsp_ok := List.all_eq_true.mp splitsAll4_ok k.val (List.mem_range.mpr k.isLt)
  rw [Frontier580WordCache.entry k] at hsp_ok
  rw [evalSplitsShortFast_rat c hc1 hc4 tden tabT hh htr j.val j.isLt
    (splits (FrontierWords.indexedWord4 k)) _ hsp_ok] at hcast
  rw [← shortMixedWord_eq_splits (shortH c) j.val (FrontierWords.indexedWord4 k)
    (FrontierWords.length_le4 (FrontierWords.indexedWord4_mem k))] at hcast
  have hrd0 : (rden4_right : ℚ) ≠ 0 := by norm_num [rden4_right]
  have htd0 : (tden : ℚ) ≠ 0 := by exact_mod_cast htden.ne'
  have hrden0 : (rhoDen j.val : ℚ) ≠ 0 := by unfold rhoDen; push_cast; positivity
  have hcomb0 : (rden4_right : ℚ) * (tden : ℚ) * (rhoDen j.val : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hrd0 htd0) hrden0
  have hlin : ((rden4_right : ℚ) * (tden : ℚ) * (rhoDen j.val : ℚ)) * (FortyBoxArray.read tabC j k : ℚ) =
      ((rden4_right : ℚ) * (tden : ℚ) * (rhoDen j.val : ℚ)) *
        ((denCb : ℚ) * FrontierCubature.shortMixedWord (shortH c) j.val (FrontierWords.indexedWord4 k)) := by
    linear_combination hcast
  exact mul_left_cancel₀ hcomb0 hlin

#print axioms shortGram_of_check
#print axioms shortMixedWord_eq_splits
#print axioms truncShort_of_check
#print axioms cBenInl_of_check
end
end FrontierShortMixedProof5
