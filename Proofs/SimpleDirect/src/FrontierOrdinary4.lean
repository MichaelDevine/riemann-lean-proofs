/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Ordinary ten-bin moments for words of at most four letters.
   Degree-four companion of `FrontierFamilies`, `FrontierOrdinary` and `FrontierActualOrdinary`:
   the four-letter kernel as a symmetrized family, the two new Gram entries (three letters
   against four, four against four), the table `ordinary4`, and the RH moment limit. The
   statements need only the length bound (and, for the limit, `valid`); no word list is used. -/
import FrontierActualOrdinary
import FrontierQuarticBV
noncomputable section
open MeasureTheory Distinct67
open scoped BigOperators
namespace FrontierWords
set_option linter.all false

/-- The 24 orderings of four letters. -/
def family4 (a b c d : ℕ) : Fin 24 → Fin 4 → ℕ :=
  ![![a,b,c,d],
    ![a,b,d,c],
    ![a,c,b,d],
    ![a,c,d,b],
    ![a,d,b,c],
    ![a,d,c,b],
    ![b,a,c,d],
    ![b,a,d,c],
    ![b,c,a,d],
    ![b,c,d,a],
    ![b,d,a,c],
    ![b,d,c,a],
    ![c,a,b,d],
    ![c,a,d,b],
    ![c,b,a,d],
    ![c,b,d,a],
    ![c,d,a,b],
    ![c,d,b,a],
    ![d,a,b,c],
    ![d,a,c,b],
    ![d,b,a,c],
    ![d,b,c,a],
    ![d,c,a,b],
    ![d,c,b,a]]

set_option maxHeartbeats 1600000 in
theorem physical4 (p : ℝ) (a b c d : ℕ) :
    ((word [a, b, c, d]).kern.dilate p) = Kern.single 4 (symRight p (family4 a b c d)) := by
  rw [kernel_four]
  ext r x
  by_cases hd : r=4
  · subst r
    simp [Kern.dilate,WPB.WK.single_f_self,symRight,family4,Fin.sum_univ_succ,Fin.prod_univ_succ,scaled,
      FrontierMarked.quad,FrontierMarked.triple] <;> ring
  · simp [Kern.dilate,WPB.WK.single_f_ne _ hd]

theorem pad3 {m : ℕ} (a : Fin m → Fin 3 → ℕ) (i : Fin m) :
    padded a i = ![some (a i 0), some (a i 1), some (a i 2), none] := by
  funext k; fin_cases k <;> rfl

/-- Three letters against four: one letter of the longer word is deleted. -/
def o34 (a b c e f g h : ℕ) : ℚ :=
  -psi * (deletion e*o33 a b c f g h + deletion f*o33 a b c e g h +
    deletion g*o33 a b c e f h + deletion h*o33 a b c e f g)

set_option maxHeartbeats 1600000 in
theorem entry34 (a b c e f g h : ℕ) :
    adjacentGram psi (family3 a b c) (family4 e f g h) = o34 a b c e f g h := by
  simp [adjacentGram,tensorGram,entry,pad3,family3,family4,o34,o33,Fin.sum_univ_succ,Fin.prod_univ_succ] <;> ring

/-- Four letters against four: the permanent of the four by four covariance matrix, expanded
along the first letter. -/
def o44 (a b c d e f g h : ℕ) : ℚ :=
  covariance a e*o33 b c d f g h + covariance a f*o33 b c d e g h +
    covariance a g*o33 b c d e f h + covariance a h*o33 b c d e f g

set_option maxHeartbeats 6400000 in
theorem entry44 (a b c d e f g h : ℕ) :
    sameGram psi (family4 a b c d) (family4 e f g h) = o44 a b c d e f g h := by
  simp [sameGram,tensorGram,entry,family4,o44,o33,Fin.sum_univ_succ,Fin.prod_univ_succ] <;> ring

/-- The ordinary table for words of at most four letters. It agrees with `ordinary` when both
words have at most three letters. -/
def ordinary4 : List ℕ → List ℕ → ℚ
  | [a, b, c], [e, f, g, h] => o34 a b c e f g h
  | [a, b, c, d], [e, f, g] => o34 e f g a b c d
  | [a, b, c, d], [e, f, g, h] => o44 a b c d e f g h
  | u, v => ordinary u v

theorem shape4 {w : List ℕ} (h : w.length≤4) :
    w=[] ∨ (∃a,w=[a]) ∨ (∃a b,w=[a,b]) ∨ (∃a b c,w=[a,b,c]) ∨ (∃a b c d,w=[a,b,c,d]) := by
  rcases w with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨x,rest⟩⟩⟩⟩⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨_,rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨_,_,rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_,_,_,rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_,_,_,_,rfl⟩)))
  · simp at h; omega

theorem ordinary4_low {u v : List ℕ} (hu : u.length≤3) (hv : v.length≤3) :
    ordinary4 u v = ordinary u v := by
  rcases u with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,rest⟩⟩⟩⟩ <;>
    rcases v with _ | ⟨e,_ | ⟨f,_ | ⟨g,_ | ⟨h,rest'⟩⟩⟩⟩ <;>
    first | rfl | (simp at hu; omega) | (simp at hv; omega)

/-- The pairing of the dilated kernels of two words of at most four letters is the rational
table entry. -/
theorem actual_ordinary4 {u v : List ℕ} (hu : u.length≤4) (hv : v.length≤4) :
    pairing ((word u).kern.dilate (psi:ℝ)) ((word v).kern.dilate (psi:ℝ)) = (ordinary4 u v:ℝ) := by
  have hp : 0 < psi := by norm_num [psi]
  rcases shape4 hu with rfl | ⟨a,rfl⟩ | ⟨a,b,rfl⟩ | ⟨a,b,c,rfl⟩ | ⟨a,b,c,d,rfl⟩ <;>
    rcases shape4 hv with rfl | ⟨e,rfl⟩ | ⟨e,f,rfl⟩ | ⟨e,f,g,rfl⟩ | ⟨e,f,g,h,rfl⟩
  · have hE : ordinary4 [] [] = o00 := rfl
    rw [hE]
    simp only [physical0, physical1, physical2, physical3, physical4]
    rw [same_pair hp, entry00]
  · have hE : ordinary4 [] [e] = o01  e := rfl
    rw [hE]
    simp only [physical0, physical1, physical2, physical3, physical4]
    rw [adjacent_pair hp, entry01]
  · have hE : ordinary4 [] [e, f] = 0 := rfl
    rw [hE]
    simp only [physical0, physical1, physical2, physical3, physical4]
    rw [Rat.cast_zero]; exact JointMarginalMoments.separated_pairing _ _ (by decide) (by decide) (by decide)
  · have hE : ordinary4 [] [e, f, g] = 0 := rfl
    rw [hE]
    simp only [physical0, physical1, physical2, physical3, physical4]
    rw [Rat.cast_zero]; exact JointMarginalMoments.separated_pairing _ _ (by decide) (by decide) (by decide)
  · have hE : ordinary4 [] [e, f, g, h] = 0 := rfl
    rw [hE]
    simp only [physical0, physical1, physical2, physical3, physical4]
    rw [Rat.cast_zero]; exact JointMarginalMoments.separated_pairing _ _ (by decide) (by decide) (by decide)
  · have hE : ordinary4 [a] [] = o01  a := rfl
    rw [hE]
    simp only [physical0, physical1, physical2, physical3, physical4]
    rw [pairing_comm, adjacent_pair hp, entry01]
  · have hE : ordinary4 [a] [e] = o11 a e := rfl
    rw [hE]
    simp only [physical0, physical1, physical2, physical3, physical4]
    rw [same_pair hp, entry11]
  · have hE : ordinary4 [a] [e, f] = o12 a e f := rfl
    rw [hE]
    simp only [physical0, physical1, physical2, physical3, physical4]
    rw [adjacent_pair hp, entry12]
  · have hE : ordinary4 [a] [e, f, g] = 0 := rfl
    rw [hE]
    simp only [physical0, physical1, physical2, physical3, physical4]
    rw [Rat.cast_zero]; exact JointMarginalMoments.separated_pairing _ _ (by decide) (by decide) (by decide)
  · have hE : ordinary4 [a] [e, f, g, h] = 0 := rfl
    rw [hE]
    simp only [physical0, physical1, physical2, physical3, physical4]
    rw [Rat.cast_zero]; exact JointMarginalMoments.separated_pairing _ _ (by decide) (by decide) (by decide)
  · have hE : ordinary4 [a, b] [] = 0 := rfl
    rw [hE]
    simp only [physical0, physical1, physical2, physical3, physical4]
    rw [Rat.cast_zero]; exact JointMarginalMoments.separated_pairing _ _ (by decide) (by decide) (by decide)
  · have hE : ordinary4 [a, b] [e] = o12 e a b := rfl
    rw [hE]
    simp only [physical0, physical1, physical2, physical3, physical4]
    rw [pairing_comm, adjacent_pair hp, entry12]
  · have hE : ordinary4 [a, b] [e, f] = o22 a b e f := rfl
    rw [hE]
    simp only [physical0, physical1, physical2, physical3, physical4]
    rw [same_pair hp, entry22]
  · have hE : ordinary4 [a, b] [e, f, g] = o23 a b e f g := rfl
    rw [hE]
    simp only [physical0, physical1, physical2, physical3, physical4]
    rw [adjacent_pair hp, entry23]
  · have hE : ordinary4 [a, b] [e, f, g, h] = 0 := rfl
    rw [hE]
    simp only [physical0, physical1, physical2, physical3, physical4]
    rw [Rat.cast_zero]; exact JointMarginalMoments.separated_pairing _ _ (by decide) (by decide) (by decide)
  · have hE : ordinary4 [a, b, c] [] = 0 := rfl
    rw [hE]
    simp only [physical0, physical1, physical2, physical3, physical4]
    rw [Rat.cast_zero]; exact JointMarginalMoments.separated_pairing _ _ (by decide) (by decide) (by decide)
  · have hE : ordinary4 [a, b, c] [e] = 0 := rfl
    rw [hE]
    simp only [physical0, physical1, physical2, physical3, physical4]
    rw [Rat.cast_zero]; exact JointMarginalMoments.separated_pairing _ _ (by decide) (by decide) (by decide)
  · have hE : ordinary4 [a, b, c] [e, f] = o23 e f a b c := rfl
    rw [hE]
    simp only [physical0, physical1, physical2, physical3, physical4]
    rw [pairing_comm, adjacent_pair hp, entry23]
  · have hE : ordinary4 [a, b, c] [e, f, g] = o33 a b c e f g := rfl
    rw [hE]
    simp only [physical0, physical1, physical2, physical3, physical4]
    rw [same_pair hp, entry33]
  · have hE : ordinary4 [a, b, c] [e, f, g, h] = o34 a b c e f g h := rfl
    rw [hE]
    simp only [physical0, physical1, physical2, physical3, physical4]
    rw [adjacent_pair hp, entry34]
  · have hE : ordinary4 [a, b, c, d] [] = 0 := rfl
    rw [hE]
    simp only [physical0, physical1, physical2, physical3, physical4]
    rw [Rat.cast_zero]; exact JointMarginalMoments.separated_pairing _ _ (by decide) (by decide) (by decide)
  · have hE : ordinary4 [a, b, c, d] [e] = 0 := rfl
    rw [hE]
    simp only [physical0, physical1, physical2, physical3, physical4]
    rw [Rat.cast_zero]; exact JointMarginalMoments.separated_pairing _ _ (by decide) (by decide) (by decide)
  · have hE : ordinary4 [a, b, c, d] [e, f] = 0 := rfl
    rw [hE]
    simp only [physical0, physical1, physical2, physical3, physical4]
    rw [Rat.cast_zero]; exact JointMarginalMoments.separated_pairing _ _ (by decide) (by decide) (by decide)
  · have hE : ordinary4 [a, b, c, d] [e, f, g] = o34 e f g a b c d := rfl
    rw [hE]
    simp only [physical0, physical1, physical2, physical3, physical4]
    rw [pairing_comm, adjacent_pair hp, entry34]
  · have hE : ordinary4 [a, b, c, d] [e, f, g, h] = o44 a b c d e f g h := rfl
    rw [hE]
    simp only [physical0, physical1, physical2, physical3, physical4]
    rw [same_pair hp, entry44]

/-- RH moment limit of the ordinary table for valid words of at most four letters. -/
theorem ordinary_RH4 (rh : RiemannHypothesis) (h : TMA.HeightWeight) {u v : List ℕ}
    (vu : valid u=true) (hu : u.length≤4) (vv : valid v=true) (hv : v.length≤4) :
    MomentLimit h (fun T z => (((word u).eval (psi:ℝ) T z) *
      star ((word v).eval (psi:ℝ) T z)).re)
      (ordinary4 u v:ℝ) := by
  obtain ⟨ri,li⟩ := admissible_valid vu
  obtain ⟨rj,lj⟩ := admissible_valid vv
  rw [← actual_ordinary4 hu hv]
  exact word_mean rh h (by norm_num [psi]) (by norm_num [psi]) _ _ ri rj li lj

#print axioms physical4
#print axioms entry34
#print axioms entry44
#print axioms actual_ordinary4
#print axioms ordinary_RH4
end FrontierWords
end
