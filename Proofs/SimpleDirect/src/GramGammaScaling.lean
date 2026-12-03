/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramGammaCoefficientDirect
import GramGammaBracket

open MeasureTheory Filter Topology Complex BHB BHB.M2 BHB.MTP
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace FortyBoxGram.Physical
open FortyBoxMarked Native

def undoFactor (m : ℕ) : ℂ := (-1:ℂ)^m*(m ! : ℂ)

private theorem undo_scaled (L : ℂ) (hL : L ≠ 0) (x : ℂ) (m : ℕ) :
    (L^m*undoFactor m)*((-(x/L))^m/(m ! : ℂ))=x^m := by
  have hn : (m ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero m)
  calc _ = (L*(-1)*(-(x/L)))^m := by
             unfold undoFactor; rw [mul_pow,mul_pow]; field_simp [hn] <;> ring
       _ = _ := by rw [show L*(-1)*(-(x/L))=x by field_simp [hL] <;> ring]

def htNormal (w : Weight) (q : ℕ) (T : ℝ) : ℂ :=
  (htMoment w T q/(T*Real.log T^(q+1)):ℝ)

def brFactor (w : Weight) (d : BrMon) (T : ℝ) : ℂ :=
  let L := (Real.log T:ℂ)
  (d.c:ℂ)*undoFactor d.m*undoFactor d.n*htNormal w d.q T*(L^(d.q+d.m+d.n)/L^3)

def brLimit (w : Weight) (d : BrMon) : ℂ :=
  if d.q+d.m+d.n=3 then (d.c:ℂ)*undoFactor d.m*undoFactor d.n*((w.kap1/(2*π):ℝ):ℂ) else 0

theorem brFactor_tendsto (wt : Weight) (d : BrMon) (hd : d ∈ brList) :
    Tendsto (brFactor wt d) atTop (nhds (brLimit wt d)) := by
  have hq := br_degree d hd
  have hx : d.q≤3 := by omega
  have hn : Tendsto (htNormal wt d.q) atTop (nhds ((wt.kap1/(2*π):ℝ):ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (htMoment_lead wt d.q hx)
  let N := d.q+d.m+d.n
  have hN : N≤3 := hq
  have hr : Tendsto (fun T : ℝ => (Real.log T:ℂ)^N/(Real.log T:ℂ)^3) atTop
      (nhds (if N=3 then 1 else 0)) := by
    by_cases he : N=3
    · rw [if_pos he,he]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
      rw [div_self (pow_ne_zero _ (ofReal_ne_zero.mpr (Real.log_pos hT).ne'))]
    · rw [if_neg he]
      have hi : Tendsto (fun T : ℝ => (Real.log T)⁻¹) atTop (nhds 0) := Real.tendsto_log_atTop.inv_tendsto_atTop
      have hc : Tendsto (fun T : ℝ => (Real.log T:ℂ)⁻¹) atTop (nhds 0) := by
        simpa only [Function.comp_def,ofReal_inv,ofReal_zero] using (Complex.continuous_ofReal.tendsto _).comp hi
      have hlt : 0<3-N := by omega
      apply (show Tendsto (fun T : ℝ => ((Real.log T:ℂ)⁻¹)^(3-N)) atTop (nhds 0) from
        by simpa only [zero_pow hlt.ne'] using hc.pow (3-N)).congr'
      filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
      have hh : (Real.log T:ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.log_pos hT).ne'
      let x := (Real.log T:ℂ)
      change (x⁻¹)^(3-N)=x^N/x^3
      rw [inv_pow]; apply (eq_div_iff (pow_ne_zero _ hh)).mpr
      calc (x^(3-N))⁻¹*x^3=(x^(3-N))⁻¹*x^((3-N)+N) := by rw [Nat.sub_add_cancel hN]
           _=x^N := by rw [pow_add,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hh),one_mul]
  have H := ((hn.const_mul ((d.c:ℂ)*undoFactor d.m*undoFactor d.n)).mul hr)
  have eq : ((d.c:ℂ)*undoFactor d.m*undoFactor d.n*((wt.kap1/(2*π):ℝ):ℂ))*(if N=3 then 1 else 0) =
      brLimit wt d := by
    by_cases he : N=3
    · rw [if_pos he,brLimit,if_pos he,mul_one]
    · rw [if_neg he,brLimit,if_neg he,mul_zero]
  rw [eq] at H
  exact H

theorem brFactor_atom (wt : Weight) (d : BrMon) {T : ℝ} (hT : 1<T) (B x y : ℂ) :
    let L := (Real.log T:ℂ)
    (d.c:ℂ)*B*x^d.m*y^d.n*(htMoment wt T d.q:ℂ)/((T:ℂ)*L^3) =
      brFactor wt d T * ((L*B)*((-(x/L))^d.m/(d.m ! : ℂ))*((-(y/L))^d.n/(d.n ! : ℂ))) := by
  let L := (Real.log T:ℂ)
  have hp : L ≠ 0 := ofReal_ne_zero.mpr (Real.log_pos hT).ne'
  have ht : (T:ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans hT).ne'
  let A := ((-(x/L))^d.m/(d.m ! : ℂ))
  let D := ((-(y/L))^d.n/(d.n ! : ℂ))
  calc _ = (d.c:ℂ)*B*((L^d.m*undoFactor d.m)*A)*((L^d.n*undoFactor d.n)*D)*(htMoment wt T d.q:ℂ)/((T:ℂ)*L^3) := by
              rw [show L^d.m*undoFactor d.m*A=x^d.m from undo_scaled L hp x _,show L^d.n*undoFactor d.n*D=y^d.n from undo_scaled L hp y _]
       _ = brFactor wt d T*((L*B)*A*D) := by
              unfold brFactor htNormal
              simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,pow_add,pow_one]
              change _= (d.c:ℂ)*undoFactor d.m*undoFactor d.n*((htMoment wt T d.q:ℂ)/((T:ℂ)*(L^d.q*L)))*
                (L^d.q*L^d.m*L^d.n/L^3)*((L*B)*A*D)
              field_simp [hp,ht] <;> ring
end FortyBoxGram.Physical
end
