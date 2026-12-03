/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   The high-slope clipped projection now uses actual RH physical cross moments
   for every native ordinary word and each fixed polynomial. -/
import MixedPhysicalPairTable
import ClippedPolynomialProvider

noncomputable section
open MeasureTheory Distinct67 Polynomial
namespace FortyBoxPhysicalWords

theorem native_polynomial_word (rh : RiemannHypothesis) (wt : BHB.Weight)
    (q : M40Ordinary.Word) (hq : q∈M40Ordinary.words) (P : Polynomial ℝ) (hp : P.eval 0=0) :
    MomentLimit wt.toHeightWeight (fun T z => (detector P (M40Mixed.θ:ℝ) T z *
      star ((word q).eval (M40Ordinary.psi:ℝ) T z)).re)
      (FortyBoxSpline.wordFunctional q (FortyBoxSpline.taperGradient P)) :=
  FortyBoxSpline.polynomial_word wt.toHeightWeight (fun T z=>(word q).eval (M40Ordinary.psi:ℝ) T z)
    q (M40Mixed.θ:ℝ) (all_native rh wt q hq) P hp

#print axioms native_polynomial_word
end FortyBoxPhysicalWords
end
