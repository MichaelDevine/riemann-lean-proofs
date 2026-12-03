/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   The inputs of the PPT-DET block of grade `c ≤ 4`, under RH. The mixed columns are
   `A_w conj A_v` for words `w`, `v` of at most one letter with `cost w ≤ 10 - c` and
   `cost v ≤ c` (`detColumns c`). The mean of `Re (d · conj (A_w conj A_v))` for the short
   detector `d` tends to the rational `pptDetQ (shortH c) j (w, v)`:
   * `w = v = ∅`: the Hermitian value against the empty word;
   * `v = ∅`: the Hermitian mixed value `shortMixedWord`;
   * `w = ∅`: the forward value `shortForwardWord`;
   * one letter each: `pptDetPair` (`ShortTripleValue`). -/
import ShortTripleValue
noncomputable section
open MeasureTheory Filter Topology Distinct67 Polynomial FortyBoxMarked FortyBoxMarked.Mixed
open FrontierWords
open FrontierMixedTable (cm)
open scoped BigOperators
namespace Frontier580
open FrontierCubature
open Frontier318 (RawWord Pair sample value field word_value)
set_option maxRecDepth 100000

/-- The rational mixed value of a short detector of taper power `n + 1` at the cut `ψ H` against
the column `A_w conj A_v`. -/
def pptDetQ (H : ℚ) (n : ℕ) : Pair → ℚ
  | ([], []) => shortMixedWord H n []
  | ([a], []) => shortMixedWord H n [a]
  | ([], [b]) => shortForwardWord H n [b]
  | ([a], [b]) => pptDetPair H n a b
  | _ => 0

theorem pptDetQ_nn (H : ℚ) (n : ℕ) : pptDetQ H n ([], []) = shortMixedWord H n [] := rfl
theorem pptDetQ_an (H : ℚ) (n a : ℕ) : pptDetQ H n ([a], []) = shortMixedWord H n [a] := rfl
theorem pptDetQ_nb (H : ℚ) (n b : ℕ) : pptDetQ H n ([], [b]) = shortForwardWord H n [b] := rfl
theorem pptDetQ_ab (H : ℚ) (n a b : ℕ) : pptDetQ H n ([a], [b]) = pptDetPair H n a b := rfl

theorem word_nil_eval (T : ℝ) (z : ℂ) : (word []).eval (psi:ℝ) T z = 1 := by
  simp [word, Word.eval]

/-- The mixed limit of a short detector against one PPT-DET column. -/
theorem pptdet_pair_limit (rh : RiemannHypothesis) (wt : BHB.Weight) {c : ℕ} (hc : c ≤ 4)
    (j : Fin 6) {w v : List ℕ} (hw : valid w = true) (hv : valid v = true) (hwl : w.length ≤ 1)
    (hvl : v.length ≤ 1) (hcw : cost w ≤ 10 - c) (hcv : cost v ≤ c) :
    MomentLimit wt.toHeightWeight (fun T z => (shortDetector c j T z *
      star ((word w).eval (psi:ℝ) T z * star ((word v).eval (psi:ℝ) T z))).re)
      ((pptDetQ (shortH c) j.val (w, v) : ℚ) : ℝ) := by
  match w, v, hw, hv, hwl, hvl, hcw, hcv with
  | [], [], hw, _, _, _, _, _ =>
    rw [pptDetQ_nn]
    have h := short_mixed_word rh wt hc j hw (by simp)
    refine MomentLimit.congr (fun T z => ?_) h
    rw [word_nil_eval]
    simp
  | [a], [], hw, _, _, _, _, _ =>
    rw [pptDetQ_an]
    have h := short_mixed_word rh wt hc j hw (by simp)
    refine MomentLimit.congr (fun T z => ?_) h
    rw [word_nil_eval]
    simp
  | [], [b], _, hv, _, _, _, hcv =>
    rw [pptDetQ_nb]
    have h := short_forward_word rh wt hc j hv (by simp) hcv
    refine MomentLimit.congr (fun T z => ?_) h
    rw [word_nil_eval]
    simp
  | [a], [b], hw, hv, _, _, hcw, hcv =>
    rw [pptDetQ_ab]
    have h := triple_word rh wt hc j hw hv hcw hcv
    have hθH : ((shortTheta c : ℚ) : ℝ) = (psi:ℝ) * ((shortH c : ℚ) : ℝ) := by
      rw [shortTheta_eq]; push_cast; ring
    rw [hθH, tripleValue_word (shortH c) (shortH_pos hc) j.val a b hw] at h
    refine MomentLimit.congr (fun T z => ?_) h
    rw [star_mul', star_star, mul_assoc]
  | _ :: _ :: _, _, _, _, hwl, _, _, _ => simp at hwl
  | _, _ :: _ :: _, _, _, _, hvl, _, _ => simp at hvl

/-- Membership in the PPT-DET column list. -/
theorem det_mem {c : ℕ} {p : Pair} (hp : p ∈ detColumns c) :
    (p.1 ∈ words ∧ p.1.length ≤ 1 ∧ cost p.1 ≤ 10 - c) ∧
      (p.2 ∈ words ∧ p.2.length ≤ 1 ∧ cost p.2 ≤ c) := by
  obtain ⟨w, hw, h1⟩ := List.mem_flatMap.mp hp
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h1
  simp only [List.mem_filter, decide_eq_true_eq] at hw hv
  exact ⟨hw, hv⟩

/-- The rational mixed table of the short detectors of grade `c` on the PPT-DET columns. -/
def pptDetMixedQ (c : ℕ) : Matrix (Fin 6) (Fin (detColumns c).length) ℚ := fun j k =>
  pptDetQ (shortH c) j.val ((detColumns c).get k)

/-- The inputs of the PPT-DET block of grade `c ≤ 4` under RH: the short detectors vanish at
repeated zeros, their Gram means tend to `shortGramQ c` and their mixed means against the
PPT-DET columns tend to `pptDetMixedQ c`. -/
theorem short_pptdet_inputs (rh : RiemannHypothesis) (wt : BHB.Weight) {c : ℕ} (hc : c ≤ 4) :
    ShortDetectorInputs wt.toHeightWeight (shortDetector c) (cutCol (detColumns c))
      (castM4 (shortGramQ c)) (castM4 (pptDetMixedQ c)) where
  vanish := fun j T z hz => short_vanish c j T z hz
  gram := fun i j => short_gram rh wt hc i j
  mixed := by
    intro j k
    obtain ⟨⟨hw1, hw2, hw3⟩, ⟨hv1, hv2, hv3⟩⟩ := det_mem (List.get_mem (detColumns c) k)
    have h := pptdet_pair_limit rh wt hc j (listed_valid hw1) (listed_valid hv1) hw2 hv2 hw3 hv3
    refine MomentLimit.congr (fun T z => ?_) h
    change _ = (shortDetector c j T z * star (sample (field (psi:ℝ) T z) ((detColumns c).get k))).re
    rw [sample, ← word_value, ← word_value]

#print axioms pptdet_pair_limit
#print axioms short_pptdet_inputs
end Frontier580
end
