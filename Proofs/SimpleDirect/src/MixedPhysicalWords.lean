/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   The ordinary forty-box words as actual Dirichlet polynomials in
   Knausgård's localized RH word theorem. -/
import LocalisedPublic
import M40Mixed

noncomputable section
open MeasureTheory Filter Topology Distinct67 Polynomial
open scoped BigOperators
namespace FortyBoxPhysicalWords

def left (c : ℕ) : ℝ := ((c/2 : ℕ):ℝ)/40
def right (c : ℕ) : ℝ := (((c/2 : ℕ):ℝ)+1)/40
def affine (c : ℕ) (t : ℝ) : ℝ :=
  if c%2=0 then 1 else 40*t-((c/2 : ℕ):ℝ)-(M40Ordinary.center (c/2):ℝ)
def taper (c : ℕ) : ℝ → ℝ := (Set.Ico (left c) (right c)).indicator (affine c)
def letter (c : ℕ) : Letter := .J (taper c) (right c)
def word : M40Ordinary.Word → Word
  | .empty => 0
  | .one a => {letter a}
  | .two a b => letter a ::ₘ {letter b}

theorem supports (c : ℕ) (x : ℝ) (hx : taper c x ≠ 0) :
    left c ≤ x ∧ x < right c := by
  by_contra h
  exact hx (Set.indicator_of_notMem (show x ∉ Set.Ico (left c) (right c) from h) _)

theorem affine_continuous (c : ℕ) : Continuous (affine c) := by
  unfold affine
  split_ifs <;> fun_prop

theorem taperRegular (c : ℕ) : FnRegular (fun u : Fin 1 → ℝ => taper c (u 0)) := by
  let a := left c
  let b := right c
  have ha : 0 ≤ a := by dsimp [a,left]; positivity
  have H := affine_continuous c
  have B := isCompact_Icc (a:=a) (b:=b)
  obtain ⟨M,hM⟩ := B.exists_bound_of_continuousOn H.continuousOn
  have Hσ : Measurable (taper c) := H.measurable.indicator measurableSet_Ico
  refine ⟨Hσ.comp (measurable_pi_apply 0),⟨max M 0,?_⟩,⟨b,?_⟩,?_⟩
  · intro u
    by_cases h : u 0 ∈ Set.Ico a b
    · have hm := hM (u 0) ⟨h.1,h.2.le⟩
      rw [Real.norm_eq_abs] at hm
      rw [taper,Set.indicator_of_mem h]
      exact hm.trans (le_max_left _ _)
    · rw [taper,Set.indicator_of_notMem h,abs_zero]
      exact le_max_right _ _
  · intro u hu i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi]
    have h := supports c _ hu
    exact ⟨ha.trans h.1,h.2.le⟩
  · have aecont : ∀ᵐ x ∂(volume:Measure ℝ), ContinuousAt (taper c) x := by
      have hna : ∀ᵐ x ∂(volume:Measure ℝ), x ≠ a := by rw [ae_iff]; simpa only [not_not,Set.setOf_eq_eq_singleton] using measure_singleton (μ:=volume) a
      have hnb : ∀ᵐ x ∂(volume:Measure ℝ), x ≠ b := by rw [ae_iff]; simpa only [not_not,Set.setOf_eq_eq_singleton] using measure_singleton (μ:=volume) b
      filter_upwards [hna,hnb] with x hx hy
      rcases lt_or_gt_of_ne hx with hx|hx
      · apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
        filter_upwards [gt_mem_nhds hx] with y h
        exact Set.indicator_of_notMem (fun hm : y ∈ Set.Ico a b => (not_le.mpr h) hm.1) _
      · rcases lt_or_gt_of_ne hy with hy|hy
        · apply H.continuousAt.congr_of_eventuallyEq
          filter_upwards [lt_mem_nhds hx,gt_mem_nhds hy] with y h k
          exact Set.indicator_of_mem (show y ∈ Set.Ico a b from ⟨h.le,k⟩) _
        · apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
          filter_upwards [lt_mem_nhds hy] with y h
          exact Set.indicator_of_notMem (fun hm : y ∈ Set.Ico a b => (not_lt.mpr h.le) hm.2) _
    have heval := Measure.quasiMeasurePreserving_eval (fun _ : Fin 1 => (volume:Measure ℝ)) (0:Fin 1)
    exact (heval.ae aecont).mono fun u hu => hu.comp (continuous_apply (0:Fin 1)).continuousAt

theorem letterRegular {c : ℕ} (hc : c < 80) : (letter c).Regular := by
  have hn : c/2 < 40 := by omega
  have H : ((c/2:ℕ):ℝ) + 1 ≤ 40 := by exact_mod_cast (show c/2+1≤40 by omega)
  change 0 < right c ∧ right c ≤ 1 ∧ _ ∧ _
  refine ⟨by unfold right; positivity, by unfold right; linarith, taperRegular c,?_⟩
  intro x hx
  have h := supports c x hx
  exact ⟨(show 0 ≤ left c by unfold left; positivity).trans h.1,h.2.le⟩

def valid : M40Ordinary.Word → Bool
  | .empty => true
  | .one a => decide (a < 80)
  | .two a b => decide (a < 80 ∧ b < 80 ∧ a/2+b/2+2 ≤ 40)

theorem listedValid {w : M40Ordinary.Word} (hw : w ∈ M40Ordinary.words) : valid w = true := by
  have hall : M40Ordinary.words.all valid = true := by decide +kernel
  exact List.all_eq_true.mp hall w hw

theorem word_admissible {w : M40Ordinary.Word} (hw : valid w = true) :
    (word w).Regular ∧ (word w).len ≤ 1 := by
  cases w with
  | empty => simp [word,Word.Regular,Word.len]
  | one a =>
    have h : a<80 := of_decide_eq_true hw
    have ha := letterRegular h
    exact ⟨by simpa [word,Word.Regular] using ha,by simpa [word,Word.len,letter,Letter.len] using ha.2.1⟩
  | two a b =>
    obtain ⟨ha,hb,hab⟩ : a<80 ∧ b<80 ∧ a/2+b/2+2≤40 := of_decide_eq_true hw
    constructor
    · simpa [word,Word.Regular] using And.intro (letterRegular ha) (letterRegular hb)
    · simp only [word,Word.len,Multiset.map_cons,Multiset.sum_cons,Multiset.map_singleton,
        Multiset.sum_singleton,letter,Letter.len,right]
      have hn : ((a/2:ℕ):ℝ)+((b/2:ℕ):ℝ)+2 ≤ 40 := by exact_mod_cast hab
      linarith

/-- Applies to each of the 1,661 tabulated labels. Prime powers and collisions
are those of the actual word product and are covered by the published theorem. -/
theorem unmarked_native (rh : RiemannHypothesis) (wt : BHB.Weight) (j : ℕ)
    (q : M40Ordinary.Word) (hq : q ∈ M40Ordinary.words) :
    MomentLimit wt.toHeightWeight (fun T z => (detector (X^(j+1)) (M40Mixed.θ:ℝ) T z *
      star ((word q).eval (M40Ordinary.psi:ℝ) T z)).re)
      (Delta (X^(j+1)) (M40Mixed.θ:ℝ) (M40Ordinary.psi:ℝ) (word q).kern) := by
  obtain ⟨hreg,hlen⟩ := word_admissible (listedValid hq)
  exact Distinct67.delta_limit rh wt _ (by simp) (by norm_num [M40Mixed.θ,M40Ordinary.psi])
    (by norm_num [M40Mixed.θ,M40Ordinary.psi]) (by norm_num [M40Ordinary.psi])
    (by norm_num [M40Ordinary.psi]) _ hreg hlen

#print axioms unmarked_native
end FortyBoxPhysicalWords
end
