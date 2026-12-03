/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Connect the public finite row and column indices with physical detector
   labels, derivative exponents and native prime words. -/
import MixedMarkedWordTable
import M40FullTable
import GramLabelShape

noncomputable section
open Distinct67 Polynomial FortyBoxMarked FortyBoxMarked.Mixed
namespace FortyBoxPhysicalWords
open M40FullTable

def readMark : List ℕ → Label
  | [a] => .one a
  | [a,b] => .two a b
  | _ => .empty

def validMark : List ℕ → Bool
  | [] => true
  | [a] => decide (0<a)
  | [a,b] => decide (0<a ∧ 0<b)
  | _ => false

theorem read_valid (r : List ℕ) (hv : validMark r=true) :
    listOfLabel (readMark r)=r ∧ FortyBoxGram.Physical.ValidLabel (readMark r) := by
  cases r with
  | nil => exact ⟨rfl,fun i=>Fin.elim0 i⟩
  | cons a r =>
    cases r with
    | nil => exact ⟨rfl,fun _=>of_decide_eq_true hv⟩
    | cons b r =>
      cases r with
      | nil =>
        have H : 0<a ∧ 0<b := of_decide_eq_true hv
        refine ⟨rfl,?_⟩
        intro i
        change 1≤![a,b] i
        fin_cases i
        · exact H.1
        · exact H.2
      | cons c r => simp [validMark] at hv

theorem rows_valid : ∀ j : J, validMark (label j).1=true ∧ 0<(label j).2 := by decide +kernel

theorem selected_word (j : N) : M40FullTable.word j∈M40Ordinary.words := by
  have sz : M40Ordinary.words.length=1661 := by decide +kernel
  have hj : j.val<M40Ordinary.words.length := by rw [sz]; exact j.isLt
  simp only [M40FullTable.word,List.getElem?_eq_getElem hj,Option.getD_some]
  exact List.getElem_mem hj

def selectedDetector (j : J) (T : ℝ) (z : ℂ) : ℂ :=
  physicalDetector (readMark (label j).1) (X^(label j).2) (M40Mixed.θ:ℝ) T z

theorem selected_mixed (rh : RiemannHypothesis) (wt : BHB.Weight) (j : J) (k : N) {G : ℝ}
    (hG : MomentLimit wt.toHeightWeight (fun T z=>(selectedDetector j T z*star (selectedDetector j T z)).re) G) :
    MomentLimit wt.toHeightWeight (fun T z=>(selectedDetector j T z*
      star ((FortyBoxPhysicalWords.word (M40FullTable.word k)).eval (M40Ordinary.psi:ℝ) T z)).re)
      (M40FullTable.C j k:ℝ) := by
  obtain ⟨hv,hp⟩ := rows_valid j
  have e := (read_valid _ hv).1
  have hn : (label j).2-1+1=(label j).2 := by omega
  unfold selectedDetector at hG ⊢
  unfold M40FullTable.C
  have H := native_marked_word rh wt (readMark (label j).1) (M40FullTable.word k) (selected_word k)
    ((label j).2-1) (G:=G) (by simpa only [hn] using hG)
  simpa only [e,hn] using H

#print axioms selected_mixed
end FortyBoxPhysicalWords
end
