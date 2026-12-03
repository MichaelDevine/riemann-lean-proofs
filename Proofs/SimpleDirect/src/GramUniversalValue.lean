/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramWeightedTrace
open MeasureTheory Filter Topology Complex BHB BHB.M2 BHB.MTP
open scoped BigOperators Nat Real
noncomputable section
namespace FortyBoxGram.Physical
open FortyBoxMarked Native

def gammaJetWeight (d : BrMon) : ℂ :=
  if d.q+d.m+d.n=3 then (d.c:ℂ)*undoFactor d.m*undoFactor d.n else 0

def gammaUnit (l r : Label) (i j : ℕ) (θ ρ : ℝ) : ℂ :=
  (brList.map (fun d => gammaJetWeight d*cc ρ d.m (fun a => cc ρ d.n (fun b => crossLimitC l r i j θ 0 (a+b) 0 0 a)))).sum

def jjUnit (l r : Label) (i j : ℕ) (θ : ℝ) (a b c d : ℂ) : ℂ :=
  (2*π*I)⁻¹*sqInt (4*radius) (fun e => exp e*Zl e a b c*crossLimitC l r i j θ e a b c d)

def unitPolar (l r : Label) (i j : ℕ) (θ : ℝ) (a b c d : ℂ) :=
  jjUnit l r i j θ a b c d+jjUnit r l j i θ a b c d

def continuumValue (l r : Label) (i j : ℕ) (θ ρ : ℝ) : ℝ :=
  ((gammaUnit l r i j θ ρ+gammaUnit r l j i θ ρ)/2-DDc radius (unitPolar l r i j θ)).re

theorem gamma_unit (l r : Label) (i j : ℕ) (θ ρ : ℝ) (w : Weight) :
    gammaLead l r i j θ ρ w=((w.kap1/(2*π):ℝ):ℂ)*gammaUnit l r i j θ ρ := by
  have H (d : BrMon) : brLimit w d=((w.kap1/(2*π):ℝ):ℂ)*gammaJetWeight d := by
    by_cases h : d.q+d.m+d.n=3 <;> simp [brLimit,gammaJetWeight,h] <;> ring
  let f := fun d : BrMon => cc ρ d.m (fun a => cc ρ d.n (fun b => crossLimitC l r i j θ 0 (a+b) 0 0 a))
  have hh (u : List BrMon) : (u.map (fun d => brLimit w d*f d)).sum =
      ((w.kap1/(2*π):ℝ):ℂ)*(u.map (fun d => gammaJetWeight d*f d)).sum := by
    induction u with
    | nil => simp
    | cons d ds ih => simp only [List.map_cons,List.sum_cons,H d,ih,mul_add]; ring
  exact hh brList

theorem jj_unit (l r : Label) (i j : ℕ) (θ : ℝ) (w : Weight) (a b c d : ℂ) :
    jjLimit l r i j θ w a b c d=(w.kap1:ℂ)*jjUnit l r i j θ a b c d := by
  unfold jjLimit jjUnit
  rw [mul_left_comm (w.kap1:ℂ) ((2*π*I:ℂ)⁻¹)]
  apply congrArg (fun z : ℂ => (2*π*I:ℂ)⁻¹*z)
  rw [←sqInt_const_mul]
  apply sqInt_congr (by norm_num [radius])
  intro z _; ring

theorem trace_unit (l r : Label) (i j : ℕ) (θ ρ : ℝ) (w : Weight) :
    π*markedTraceLimit l r i j w θ ρ=w.kap1*continuumValue l r i j θ ρ := by
  have hu : polarLead l r i j θ w = fun a b c d => (w.kap1:ℂ)*unitPolar l r i j θ a b c d := by
    funext a b c d
    rw [polarLead,jj_unit,jj_unit,unitPolar,mul_add]
  unfold markedTraceLimit continuumValue
  rw [gamma_unit,gamma_unit,hu,DDc_const_mul]
  let A := gammaUnit l r i j θ ρ+gammaUnit r l j i θ ρ
  let D := DDc radius (unitPolar l r i j θ)
  have H : (π:ℂ)*((((w.kap1/(2*π):ℝ):ℂ)*gammaUnit l r i j θ ρ+
      ((w.kap1/(2*π):ℝ):ℂ)*gammaUnit r l j i θ ρ)-(w.kap1:ℂ)*D/(π:ℂ)) =
      (w.kap1:ℂ)*(A/2-D) := by
    dsimp [A]; push_cast; field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero] <;> ring
  have hr (a : ℝ) (z : ℂ) : ((a:ℂ)*z).re = a*z.re := by simp [Complex.mul_re]
  simpa only [hr,A,D] using congrArg Complex.re H
end FortyBoxGram.Physical
end
