/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Ordinary Gram of all genuine native words on actual Riemann zeta zeros. -/
import OrdinaryConcretePairings
import MixedWitnessIndices

noncomputable section
open MeasureTheory Distinct67
namespace FortyBoxPhysicalWords

def isOrdered : M40Ordinary.Word → Bool
  | .two a b => decide (a≤b)
  | _ => true

theorem listed_ordered {a b : ℕ} (h : M40Ordinary.Word.two a b∈M40Ordinary.words) : a≤b := by
  have e : M40Ordinary.words.all isOrdered=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp e _ h)

theorem pair12_table (a b c : ℕ) :
    -M40Ordinary.psi*(nativeCov a b*M40Ordinary.deletionMoment c+
      nativeCov a c*M40Ordinary.deletionMoment b)=M40Ordinary.ordinary (.one a) (.two b c) := by
  by_cases ab : a=b <;> by_cases ac : a=c <;>
    simp_all [M40Ordinary.ordinary,M40Ordinary.drops,nativeCov,eq_comm] <;> ring

theorem pair22_table (a b c d : ℕ) (hab : a≤b) (hcd : c≤d) :
    nativeCov a c*nativeCov b d+nativeCov a d*nativeCov b c=
      M40Ordinary.ordinary (.two a b) (.two c d) := by
  by_cases ac : a=c <;> by_cases bd : b=d <;> by_cases ad : a=d <;> by_cases bc : b=c <;>
    first | omega | (simp_all [M40Ordinary.ordinary,M40Ordinary.diagonal,M40Ordinary.drops,nativeCov] <;> ring)

theorem ordinary_kernel_eq (u v : M40Ordinary.Word) (hu : u∈M40Ordinary.words) (hv : v∈M40Ordinary.words) :
    pairing ((word u).kern.dilate (M40Ordinary.psi:ℝ)) ((word v).kern.dilate (M40Ordinary.psi:ℝ)) =
      (M40Ordinary.ordinary u v:ℝ) := by
  have hp : (0:ℝ)<(M40Ordinary.psi:ℝ) := by norm_num [M40Ordinary.psi]
  rw [native_kernels,native_kernels]
  cases u with
  | empty =>
    cases v with
    | empty => simpa [M40Ordinary.ordinary,M40Ordinary.diagonal] using pair00
    | one b => simpa [M40Ordinary.ordinary,M40Ordinary.drops] using pair01 hp b
    | two b c => simpa [M40Ordinary.ordinary,M40Ordinary.drops] using pair02 (M40Ordinary.psi:ℝ) b c
  | one a =>
    cases v with
    | empty => rw [pairing_comm,M40Ordinary.symmetric]; simpa [M40Ordinary.ordinary,M40Ordinary.drops] using pair01 hp a
    | one b => rw [pair11 hp]; by_cases e:a=b <;> simp [M40Ordinary.ordinary,M40Ordinary.diagonal,M40Ordinary.drops,nativeCov,e]
    | two b c => rw [pair12 hp,← pair12_table]; push_cast; rfl
  | two a b =>
    cases v with
    | empty => rw [pairing_comm,M40Ordinary.symmetric]; simpa [M40Ordinary.ordinary,M40Ordinary.drops] using pair02 (M40Ordinary.psi:ℝ) a b
    | one c => rw [pairing_comm,M40Ordinary.symmetric,pair12 hp,← pair12_table]; push_cast; rfl
    | two c d => rw [pair22 hp,← pair22_table _ _ _ _ (listed_ordered hu) (listed_ordered hv)]; push_cast; rfl

theorem ordinary_word_RH (rh : RiemannHypothesis) (w : TMA.HeightWeight)
    (u v : M40Ordinary.Word) (hu : u∈M40Ordinary.words) (hv : v∈M40Ordinary.words) :
    MomentLimit w (fun T z => ((word u).eval (M40Ordinary.psi:ℝ) T z *
      star ((word v).eval (M40Ordinary.psi:ℝ) T z)).re) (M40Ordinary.ordinary u v:ℝ) := by
  obtain ⟨ru,lu⟩ := word_admissible (listedValid hu)
  obtain ⟨rv,lv⟩ := word_admissible (listedValid hv)
  rw [← ordinary_kernel_eq u v hu hv]
  exact word_mean rh w (by norm_num [M40Ordinary.psi]) (by norm_num [M40Ordinary.psi]) (word u) (word v) ru rv lu lv

theorem selected_ordinary_RH (rh : RiemannHypothesis) (w : TMA.HeightWeight) (i j : M40FullTable.N) :
    MomentLimit w (fun T z => ((word (M40FullTable.word i)).eval (M40Ordinary.psi:ℝ) T z *
      star ((word (M40FullTable.word j)).eval (M40Ordinary.psi:ℝ) T z)).re) (M40FullTable.O i j:ℝ) :=
  ordinary_word_RH rh w _ _ (selected_word i) (selected_word j)

#print axioms selected_ordinary_RH
end FortyBoxPhysicalWords
end
