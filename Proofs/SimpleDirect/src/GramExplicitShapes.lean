/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramPoleShapeFields
import GramPhysicalResidues
open MeasureTheory Filter Topology Complex BHB.MTP
open scoped BigOperators Nat Real
open Classical
noncomputable section
namespace FortyBoxGram.Physical
open FortyBoxMarked Native

def shapeForm {d : ℕ} (r : Fin d → ℕ) (A B : Finset (Fin d)) (θ : ℝ) (P Q : ℝ → ℂ)
    (K : PrimeRole → ℝ → ℂ) (proj : ℂ →L[ℝ] ℝ) : ℝ :=
  ∑ E : Finset (Fin d), ∫ x in Set.Ici (0:Fin d → ℝ), proj (primeIntegrand θ (E∪A) (E∪B) r P Q
    (fun y => ∏ i,K (slotRole E A B i) (y i)) x)

def maskForm (l r : Label) (θ : ℝ) (P Q : ℝ → ℂ) (K : PrimeRole → ℝ → ℂ) (proj : ℂ →L[ℝ] ℝ) : ℝ :=
  ∑ t : LabelPattern l r, shapeForm (labelDegree l r t) (Pattern.leftSet t) (Pattern.rightSet t) θ P Q K proj

def maskC (l r : Label) (θ : ℝ) (P Q : ℝ → ℂ) (K : PrimeRole → ℝ → ℂ) : ℂ :=
  (maskForm l r θ P Q K Complex.reCLM:ℂ)+(maskForm l r θ P Q K Complex.imCLM:ℂ)*I

private theorem interval_scale (R S : ℝ) (a b : ℂ) (P Q X Y : ℝ → ℂ)
    (hp : ∀ t,0≤t → a*P t=X t) (hq : ∀ t,0≤t → b*Q t=Y t) :
    (a*b)*(∫ v in (0:ℝ)..max 0 (min R S), P (R-v)*Q (S-v))=
      ∫ v in (0:ℝ)..max 0 (min R S), X (R-v)*Y (S-v) := by
  by_cases hh : 0 ≤ min R S
  · rw [max_eq_right hh,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le hh] at hv
    dsimp only
    rw [←hp _ (sub_nonneg.mpr (hv.2.trans (min_le_left _ _))),←hq _ (sub_nonneg.mpr (hv.2.trans (min_le_right _ _)))]
    ring
  · rw [max_eq_left (le_of_not_ge hh)]; simp

theorem cross_explicit (l r : Label) (i j : ℕ) (θ : ℝ) (e a b c d : ℂ)
    (P Q : ℝ → ℂ) (K : PrimeRole → ℝ → ℂ)
    (hl : ∀ v,0≤v → (monoNorm i:ℂ)*Distinct67.WPC.BHB.MTP.AAm (Distinct67.WPC.monoTap i) θ (e+d) v=P v)
    (hr : ∀ v,0≤v → (monoNorm j:ℂ)*Distinct67.WPC.BHB.MTP.QQm (Distinct67.WPC.monoTap j) θ e a b c d v=Q v)
    (hk : ∀ k x, pulseFunction e a b c d k x=K k x) :
    crossLimitC l r i j θ e a b c d=maskC l r θ P Q K := by
  have one (pr : ℂ →L[ℝ] ℝ) : crossLimit l r i j θ e a b c d pr=maskForm l r θ P Q K pr := by
    unfold crossLimit maskForm
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold shapeLimit shapeForm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun E _ => ?_
    rw [←integral_const_mul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    dsimp only
    let A := Pattern.leftSet t
    let B := Pattern.rightSet t
    let R := remLog θ (E∪A) x
    let S := remLog θ (E∪B) x
    let U := fun v => Distinct67.WPC.BHB.MTP.AAm (Distinct67.WPC.monoTap i) θ (e+d) v
    let V := fun v => Distinct67.WPC.BHB.MTP.QQm (Distinct67.WPC.monoTap j) θ e a b c d v
    let M := ((∏ k,(max 0 (x k))^(labelDegree l r t k+1):ℝ):ℂ)
    let W := ∏ k,K (slotRole E A B k) (x k)
    have hprod : roleProduct e a b c d (slotRole E A B) x=W := Finset.prod_congr rfl fun k _ => hk _ _
    have H := interval_scale R S (monoNorm i:ℂ) (monoNorm j:ℂ) U V P Q hl hr
    change (monoNorm i*monoNorm j)*pr (M*roleProduct e a b c d (slotRole E A B) x*
      (∫ v in (0:ℝ)..max 0 (min R S), U (R-v)*V (S-v))) =
      pr (M*W*(∫ v in (0:ℝ)..max 0 (min R S), P (R-v)*Q (S-v)))
    rw [hprod,←H,←smul_eq_mul (a:=monoNorm i*monoNorm j),←map_smul]
    apply congrArg pr
    rw [Complex.real_smul,Complex.ofReal_mul]; ring
  rw [crossLimitC,maskC,one,one]
end FortyBoxGram.Physical
end
