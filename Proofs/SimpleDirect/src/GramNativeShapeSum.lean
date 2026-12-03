/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramCoordinatePattern

open MeasureTheory Filter Topology BHB.MTP Distinct67
open scoped BigOperators Nat Real
open Classical
noncomputable section
namespace FortyBoxGram.Physical

def rawMon {d : ℕ} (r : Fin d → ℕ) (T : ℝ) (p : Fin d → ℕ) : ℝ := ∏ k, (un T (p k))^(r k+2)
def sideProduct {d : ℕ} (A : Finset (Fin d)) (p : Fin d → ℕ) : ℕ := ∏ i ∈ A, p i

theorem mass_phase {d : ℕ} (r : Fin d → ℕ) (T : ℝ) (p : Fin d → ℕ) (a : Fin d → ℂ) :
    (rawMon r T p:ℂ)*(∏ i, a i/(p i:ℂ)) = (markedMass r T p:ℂ)*(∏ i, a i) := by
  simp only [rawMon,markedMass,Finset.prod_div_distrib,Complex.ofReal_prod,Complex.ofReal_div,
    Complex.ofReal_natCast]
  ring

def summedProfile {d : ℕ} (target : ℕ → ℕ → ℝ → ℂ → ℂ → ℂ → ℂ → ℂ → ℕ → ℕ → ℂ)
    (r : Fin d → ℕ) (A B : Finset (Fin d)) (i j : ℕ) (θ T : ℝ) (e α ν β w : ℂ) : ℂ :=
  let L := Real.log T
  ∑ p ∈ distinctPrimeTuples d (T^θ), (rawMon r T p:ℂ)*
    target i j (T^θ) (e/L) (α/L) (ν/L) (β/L) (w/L) (sideProduct A p) (sideProduct B p)

/-- Exact finite identity before taking the limit. Each mask on the
coordinates has its own continuum amplitude and the exact physical Euler
factors. The prime windows and their floor boundaries agree on both sides. -/
theorem averaged_sum_shapes {d : ℕ} (T θ : ℝ) (hT : 1 < T)
    (r : Fin d → ℕ) (A B : Finset (Fin d)) (hAB : A ∪ B=Finset.univ)
    (i j : ℕ) (e α ν β w : ℂ) :
    let L := Real.log T
    let a := Distinct67.WPC.BHB.MTP.AAm (Distinct67.WPC.monoTap i) θ (e+w)
    let q := Distinct67.WPC.BHB.MTP.QQm (Distinct67.WPC.monoTap j) θ e α ν β w
    (L:ℂ)*summedProfile averagedTerm r A B i j θ T e α ν β w =
      (monoNorm i*monoNorm j:ℂ)*∑ E : Finset (Fin d),
        truePrimeSum θ T r e α ν β w (slotRole E A B) (residualAmplitude θ (E ∪ A) (E ∪ B) a q) := by
  let L := Real.log T
  let N : ℂ := monoNorm i*monoNorm j
  let a := Distinct67.WPC.BHB.MTP.AAm (Distinct67.WPC.monoTap i) θ (e+w)
  let q := Distinct67.WPC.BHB.MTP.QQm (Distinct67.WPC.monoTap j) θ e α ν β w
  let S := distinctPrimeTuples d (T^θ)
  let H := fun E => residualAmplitude θ (E ∪ A) (E ∪ B) a q
  let f := fun (p : Fin d → ℕ) (E : Finset (Fin d)) =>
    (∏ k, arithmeticFactor (e/L) (α/L) (ν/L) (β/L) (w/L) (slotRole E A B k) (p k))*H E (fun k => un T (p k))
  let term := fun (p : Fin d → ℕ) => averagedTerm i j (T^θ) (e/L) (α/L) (ν/L) (β/L) (w/L)
    (sideProduct A p) (sideProduct B p)
  change (L:ℂ)*(∑ p ∈ S, (rawMon r T p:ℂ)*term p) =
    N*∑ E : Finset (Fin d), ∑ p ∈ S, (markedMass r T p:ℂ)*f p E
  rw [Finset.sum_comm,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpr := WPB.MB.mem_dpt.mp hp
  let x : Fin d ↪ ℕ := ⟨p,hpr.2⟩
  have hh := averagedTerm_coords T θ hT x (fun k => (hpr.1 k).2) A B hAB i j e α ν β w
  rw [mul_left_comm]
  change (rawMon r T p:ℂ)*((L:ℂ)*term p) = _
  rw [show (L:ℂ)*term p = _ from hh,mul_left_comm]
  apply congrArg (N * ·)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun E _ => ?_
  change (rawMon r T p:ℂ)*((∏ k, _/(p k:ℂ))*_) = (markedMass r T p:ℂ)*((∏ k, _)*_)
  rw [←mul_assoc,mass_phase,mul_assoc]
  rfl

end FortyBoxGram.Physical
end
