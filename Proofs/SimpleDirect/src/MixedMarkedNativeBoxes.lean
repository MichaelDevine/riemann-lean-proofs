/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Every actual marked derivative by ordinary word now has a scalar or
   rectangular integral after a single common physical diagonal estimate. -/
import MixedSymmetricBox

noncomputable section
open MeasureTheory Distinct67 Polynomial Distinct67.WPD.MMAux
open scoped BigOperators
namespace FortyBoxPhysicalWords
open FortyBoxMarked FortyBoxMarked.Mixed

theorem collapsedWord (rh : RiemannHypothesis) (wt : BHB.Weight) (l : Label)
    {q : M40Ordinary.Word} (hq : q∈M40Ordinary.words) (n d : ℕ) (K : (Fin d→ℝ)→ℝ)
    (kernel : (word q).kern=Kern.single d K) (degree : WPB.wordDeg (word q)=d) {G : ℝ}
    (hG : MomentLimit wt.toHeightWeight (fun T z => (physicalDetector l (X^(n+1)) (M40Mixed.θ:ℝ) T z *
      star (physicalDetector l (X^(n+1)) (M40Mixed.θ:ℝ) T z)).re) G) :
    MomentLimit wt.toHeightWeight (fun T z=>(physicalDetector l (X^(n+1)) (M40Mixed.θ:ℝ) T z *
      star ((word q).eval (M40Ordinary.psi:ℝ) T z)).re)
      ((d.factorial:ℝ)⁻¹*∫ u in Set.Ici (0:Fin d→ℝ),
        (M40Ordinary.psi:ℝ)⁻¹^d*K (fun i=>u i/(M40Ordinary.psi:ℝ))*externalKernel l n u) := by
  let ψ : ℝ := (M40Ordinary.psi:ℝ)
  let θ : ℝ := (M40Mixed.θ:ℝ)
  have hψ : 0<ψ := by norm_num [ψ,M40Ordinary.psi]
  have ht : 0<θ := by norm_num [θ,M40Mixed.θ,M40Ordinary.psi]
  have H := nativeMarkedMoment rh wt l (X^(n+1)) (by simp) hq ht
    (by norm_num [θ,M40Mixed.θ,M40Ordinary.psi]) hψ (by norm_num [ψ,M40Ordinary.psi]) hG
  have reg := WPB.word_kern_dilate_regular ψ hψ _ (word_admissible (listedValid hq)).1
  have E (j : ℕ) := externalIntegral l n (reg.reg j)
  rw [degree,Finset.sum_eq_single d] at H
  · rw [E d,kernel] at H
    simpa only [Kern.dilate,WPB.WK.single_f_self] using H
  · intro j _ h
    rw [E j,kernel]; simp [Kern.dilate,WPB.WK.single_f_ne _ h]
  · simp

theorem markedOneBox (rh : RiemannHypothesis) (wt : BHB.Weight) (l : Label) (a n : ℕ)
    (hw : M40Ordinary.Word.one a∈M40Ordinary.words) {G : ℝ}
    (hG : MomentLimit wt.toHeightWeight (fun T z => (physicalDetector l (X^(n+1)) (M40Mixed.θ:ℝ) T z *
      star (physicalDetector l (X^(n+1)) (M40Mixed.θ:ℝ) T z)).re) G) :
    MomentLimit wt.toHeightWeight (fun T z=>(physicalDetector l (X^(n+1)) (M40Mixed.θ:ℝ) T z *
      star ((word (.one a)).eval (M40Ordinary.psi:ℝ) T z)).re)
      (cell a (fun x=>formOne l n ((M40Ordinary.psi:ℝ)*x))) := by
  let ψ := (M40Ordinary.psi:ℝ)
  have ht : 0<ψ := by norm_num [ψ,M40Ordinary.psi]
  have H := collapsedWord rh wt l hw n 1 _ (letter_kernel a) (by simp [WPB.wordDeg,WPB.letterDeg,word,letter]) hG
  convert H using 2
  symm
  simp only [pow_one,Nat.factorial_one,Nat.cast_one,inv_one,one_mul]
  rw [← integral_indicator measurableSet_Ici,integral_fin1]
  have eh := bin_dilation a ht (formOne l n)
  rw [← integral_indicator measurableSet_Ici] at eh
  unfold cell
  rw [← eh]; congr 1; funext t
  by_cases ht0 : 0≤t
  · rw [Set.indicator_of_mem (show (fun _:Fin 1=>t) ∈ Set.Ici 0 from fun _=>ht0),
      Set.indicator_of_mem (show t∈Set.Ici (0:ℝ) from ht0)]
    rw [external_one]
  · rw [Set.indicator_of_notMem (fun k : (fun _:Fin 1=>t) ∈ Set.Ici 0 => ht0 (k 0)),
      Set.indicator_of_notMem (show t∉Set.Ici (0:ℝ) from ht0)]

theorem markedTwoBox (rh : RiemannHypothesis) (wt : BHB.Weight) (l : Label) (a b n : ℕ)
    (hw : M40Ordinary.Word.two a b∈M40Ordinary.words) {G : ℝ}
    (hG : MomentLimit wt.toHeightWeight (fun T z => (physicalDetector l (X^(n+1)) (M40Mixed.θ:ℝ) T z *
      star (physicalDetector l (X^(n+1)) (M40Mixed.θ:ℝ) T z)).re) G) :
    MomentLimit wt.toHeightWeight (fun T z=>(physicalDetector l (X^(n+1)) (M40Mixed.θ:ℝ) T z *
      star ((word (.two a b)).eval (M40Ordinary.psi:ℝ) T z)).re)
      (rectangle a b (fun z=>formTwo l n ((M40Ordinary.psi:ℝ)*z.1) ((M40Ordinary.psi:ℝ)*z.2))) := by
  have H := collapsedWord rh wt l hw n 2 _ (pair_kernel a b) (by simp [WPB.wordDeg,WPB.letterDeg,word,letter]) hG
  convert H using 2
  symm
  exact twoLetterIntegral a b (by norm_num [M40Ordinary.psi]) _ _ (formTwo_cont l n) (formTwo_swap l n)
    (fun x y _ _ => external_two l n x y)

#print axioms markedTwoBox
end FortyBoxPhysicalWords
end
