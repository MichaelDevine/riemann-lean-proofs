/- Public analytic layer from Kristian Muri Knausgård's Lean development "A formal proof, assuming the
   Riemann hypothesis, that at least 85.669% of the zeros of the Riemann zeta function are distinct"
   (28 November 2026, Apache-2.0), split by source section into modules for separate compilation.
   NOTICE.md reproduces the original notice and credits and records the one modified line.
   Redistributed by Michael Devine, mike@circumjovial.com, https://circumjovial.com
   SPDX-License-Identifier: Apache-2.0 -/
import PublicLayer046
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section Src_Distinct67_WPD_Delta_Main

open MeasureTheory Filter
open scoped BigOperators Real

noncomputable section

namespace Distinct67.WPD

theorem delta_limit (hRH : RiemannHypothesis) (w : BHB.Weight) (P : Polynomial ℝ) (hP : P.eval 0 = 0)
    {θ ψ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hψ : 0 < ψ) (hψ1 : ψ < 1)
    (A : Word) (hA : A.Regular) (hlA : A.len ≤ 1) :
    MomentLimit w.toHeightWeight (fun T z => (detector P θ T z * star (A.eval ψ T z)).re)
      (Delta P θ ψ A.kern) := by
  set R := WPB.wordDeg A with hR
  have hreg := WPB.word_kern_dilate_regular ψ hψ A hA

  have hterm : ∀ r ∈ Finset.range (R + 1), MomentLimit w.toHeightWeight
      (fun T z => (detector P θ T z * star (Xpoly (kernCoef r ((A.kern.dilate ψ).f r) T) z)).re)
      ((r.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin r → ℝ), (A.kern.dilate ψ).f r u * Dd P θ r u) := by
    intro r _
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact DeltaAux.const_limit hRH w P hP hθ hθ' _ (hreg.reg 0) (hreg.symm 0)
    · refine xu_mixed hRH w P hP hθ hθ' hψ hψ1 r hr _ (hreg.reg r) (hreg.symm r) fun u hu => ?_
      have h1 := WPB.word_kern_lenLE ψ hψ A hA r u hu
      have h2 : ψ * A.len ≤ ψ := by nlinarith
      linarith

  have hk := DeltaAux.sharp_hasKernel hψ hψ1.le A hA hlA
  have hlen : (DeltaAux.sharpPoly ψ A).len < 1 := by
    show ψ * A.len < 1
    nlinarith
  have hsq := mean_value_b hRH w.toHeightWeight (DeltaAux.sharpPoly ψ A) (DeltaAux.sharpPoly ψ A) 0 0 R R hk hk
    Kern.regular_zero Kern.regular_zero hlen hlen
  rw [pairing_zero_left] at hsq
  have hsharp := DeltaAux.cross_zero w.toHeightWeight (detector_gram hRH w P P hP hP hθ hθ') hsq
  have hsum := (MomentLimit.sum (Finset.range (R + 1)) hterm).add hsharp

  have hDelta : Delta P θ ψ A.kern = (∑ r ∈ Finset.range (R + 1),
      (r.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin r → ℝ), (A.kern.dilate ψ).f r u * Dd P θ r u) + 0 := by
    rw [add_zero]
    unfold Delta
    refine tsum_eq_sum fun r hr => ?_
    have hr' : R < r := by simp only [Finset.mem_range, not_lt] at hr; omega
    simp [WPB.word_kern_deg ψ A r hr']
  rw [hDelta]
  refine DeltaAux.momentLimit_congr_ev ?_ hsum
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT z
  rw [DeltaAux.eval_decomp hT hψ A hA z, star_add, star_sum, mul_add, Finset.mul_sum, Complex.add_re,
    Complex.re_sum]

end Distinct67.WPD
end
end Src_Distinct67_WPD_Delta_Main

section Src_Distinct67_Mixed

open MeasureTheory Filter
open scoped BigOperators Real

noncomputable section

namespace Distinct67

def varpi (n : ℕ) : ℝ := ∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d * Real.log d

def ckn (T : ℝ) (k n : ℕ) : ℝ :=
  let k' := k / Nat.gcd k n
  let n' := n / Nat.gcd k n
  if k' = 1 then (Real.log T - Real.log n') ^ 2 / 2 - varpi n'
  else if k'.Prime then Real.log k' / ((k' : ℝ) - 1) * (Real.log n' - Real.log T + Real.log k' / 2)
  else if Squarefree k' ∧ k'.primeFactors.card = 2 then
    ∏ l ∈ k'.primeFactors, Real.log l / ((l : ℝ) - 1)
  else 0

def MM (T : ℝ) (x a : ℕ → ℝ) : ℝ :=
  (Real.log T)⁻¹ ^ 2 * ∑' k : ℕ, ∑' n : ℕ, x k * a n / n * ckn T k n

def Xpoly (a : ℕ → ℝ) (s : ℂ) : ℂ := ∑' n : ℕ, (a n : ℂ) * (n : ℂ) ^ (-s)

structure CondN (h : ℝ) (R : ℕ) (M T : ℝ) (a : ℕ → ℝ) : Prop where

  supp : ∀ n, a n ≠ 0 → 1 ≤ n ∧ (n : ℝ) ≤ T ^ h ∧ n.primeFactors.card ≤ R

  bdd : ∀ n, |a n| ≤ M * ∏ p ∈ n.primeFactors, un T p

  bv : ∀ m, 1 ≤ m → ∃ wm : ℝ → ℝ, (∀ t, 0 ≤ t → |wm t| ≤ M) ∧
    eVariationOn wm (Set.Ici 0) ≤ ENNReal.ofReal M ∧
    ∀ p, p.Prime → ¬ p ∣ m → a (p * m) = un T p * wm (un T p)

def molCoef (P : Polynomial ℝ) (θ T : ℝ) (k : ℕ) : ℝ :=
  (ArithmeticFunction.moebius k : ℝ) * Ptilde P θ (un T k)

def kernCoef (d : ℕ) (K : (Fin d → ℝ) → ℝ) (T : ℝ) (n : ℕ) : ℝ :=
  if Squarefree n ∧ n.primeFactors.card = d then
    (∏ p ∈ n.primeFactors, un T p) * K (fun i => un T ((n.primeFactors.sort (· ≤ ·)).getD i 0))
  else 0

theorem mixed_general_c (hRH : RiemannHypothesis) (w : BHB.Weight) (P : Polynomial ℝ) (hP : P.eval 0 = 0)
    {θ h : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hh : 0 < h) (hh' : h < 1) (R : ℕ) (M : ℝ) (a : ℝ → ℕ → ℝ)
    (ha : ∀ᶠ T : ℝ in atTop, CondN h R M T (a T)) :
    ∀ ε > 0, ∀ᶠ T : ℝ in atTop, ∃ v : ℂ,
      HasSum (fun z : Zeta23.zetaZeroConfig.carrier => (TMA.cw w.h T z : ℂ) *
        (detector P θ T z * star (Xpoly (a T) z))) v ∧
      ‖v - ((w.kap1 * MM T (molCoef P θ T) (a T) * TMA.Dsc T : ℝ) : ℂ)‖ ≤ ε * TMA.Dsc T :=
  WPD.mixed_general_c hRH w P hP hθ hθ' hh hh' R M a (ha.mono fun _ hT => ⟨hT.supp, hT.bdd, hT.bv⟩)

theorem mm_mertens (P : Polynomial ℝ) (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) (d : ℕ)
    (K : (Fin d → ℝ) → ℝ) (hK : FnRegular K) (hKs : FnSymm K) :
    Tendsto (fun T => MM T (molCoef P θ T) (kernCoef d K T)) atTop
      (nhds ((d.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin d → ℝ), K u * Dd P θ d u)) :=
  WPD.mm_mertens P hP hθ d K hK hKs

theorem xu_mixed (hRH : RiemannHypothesis) (w : BHB.Weight) (P : Polynomial ℝ) (hP : P.eval 0 = 0)
    {θ ψ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hψ : 0 < ψ) (hψ1 : ψ < 1) (d : ℕ) (hd : 1 ≤ d)
    (K : (Fin d → ℝ) → ℝ) (hK : FnRegular K) (hKs : FnSymm K) (hKψ : ∀ u, K u ≠ 0 → ∑ i, u i ≤ ψ) :
    MomentLimit w.toHeightWeight (fun T z => (detector P θ T z * star (Xpoly (kernCoef d K T) z)).re)
      ((d.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin d → ℝ), K u * Dd P θ d u) :=
  WPD.xu_mixed hRH w P hP hθ hθ' hψ hψ1 d hd K hK hKs hKψ

theorem delta_limit (hRH : RiemannHypothesis) (w : BHB.Weight) (P : Polynomial ℝ) (hP : P.eval 0 = 0)
    {θ ψ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hψ : 0 < ψ) (hψ1 : ψ < 1)
    (A : Word) (hA : A.Regular) (hlA : A.len ≤ 1) :
    MomentLimit w.toHeightWeight (fun T z => (detector P θ T z * star (A.eval ψ T z)).re)
      (Delta P θ ψ A.kern) :=
  WPD.delta_limit hRH w P hP hθ hθ' hψ hψ1 A hA hlA

end Distinct67
end
end Src_Distinct67_Mixed

section Src_Distinct67_Inputs

open MeasureTheory Filter
open scoped BigOperators Real ComplexOrder

noncomputable section

namespace Distinct67

structure Inputs : Prop where

  mass : ∀ w : TMA.HeightWeight, MomentLimit w (fun _ _ => 1) 1

  word_mean : ∀ (w : TMA.HeightWeight) {ψ : ℝ}, 0 < ψ → ψ < 1 → ∀ A C : Word, A.Regular → C.Regular →
    A.len ≤ 1 → C.len ≤ 1 →
    MomentLimit w (fun T z => (A.eval ψ T z * star (C.eval ψ T z)).re)
      (pairing (A.kern.dilate ψ) (C.kern.dilate ψ))

  detector_gram : ∀ (w : BHB.Weight) (P R : Polynomial ℝ), P.eval 0 = 0 → R.eval 0 = 0 →
    ∀ {θ : ℝ}, 0 < θ → θ < 1 / 2 →
    MomentLimit w.toHeightWeight (fun T z => (detector P θ T z * star (detector R θ T z)).re) (Dgram P R θ)

  mixed : ∀ (w : BHB.Weight) (P : Polynomial ℝ), P.eval 0 = 0 →
    ∀ {θ ψ : ℝ}, 0 < θ → θ < 1 / 2 → 0 < ψ → ψ < 1 → ∀ A : Word, A.Regular → A.len ≤ 1 →
    MomentLimit w.toHeightWeight (fun T z => (detector P θ T z * star (A.eval ψ T z)).re)
      (Delta P θ ψ A.kern)

  loc : ∀ (w : TMA.HeightWeight) {ν : ℕ} (W : Fin ν → Window) {ψ : ℝ}, 0 < ψ → ψ < 1 →
    ∀ {nL : ℕ} (L : Fin nL → Letter), (∀ i, (L i).Regular) →
    ∀ (ι : Type) [Fintype ι] (x : ι → Loc nL), (∀ i, lpLenLE L (x i).p 1) →
    ∀ (H : Matrix (Fin ν × ι) (Fin ν × ι) ℝ), H.PosSemidef →
    ∀ (μ : ℕ) (χ : ℕ → ℝ), (∀ m, 0 ≤ χ m ∧ χ m ≤ 1) → (∀ m, m < μ → χ m = 0) →
    MomentNonneg w (fun T z =>
      χ (Zeta23.zeroMult z) * locForm W ψ T μ H (fun i => (x i).eval L ψ T z) z)

  weight : ∀ ε > 0, ∃ w : BHB.Weight, w.kap1 ≤ 1 + ε

theorem inputs_of_RH (hRH : RiemannHypothesis) : Inputs where
  mass w := by
    intro ε hε
    filter_upwards [Distinct855.mass hRH w ε hε] with T ⟨v, hv, hb⟩
    exact ⟨v, by simpa using hv, hb⟩
  word_mean w _ hψ hψ1 A C hA hC hlA hlC := word_mean hRH w hψ hψ1 A C hA hC hlA hlC
  detector_gram w P R hP hR _ hθ hθ' := detector_gram hRH w P R hP hR hθ hθ'
  mixed w P hP _ _ hθ hθ' hψ hψ1 A hA hlA := delta_limit hRH w P hP hθ hθ' hψ hψ1 A hA hlA
  loc w _ W _ hψ hψ1 _ L hL ι _ x hx H hH μ χ hχ hχμ :=
    loc_smooth hRH w W hψ hψ1 L hL ι x hx H hH μ χ hχ hχμ
  weight ε hε := by
    obtain ⟨w, hw, -⟩ := (BHB.inputs_of_RH hRH).weight ε hε
    exact ⟨w, hw⟩

end Distinct67
end
end Src_Distinct67_Inputs
