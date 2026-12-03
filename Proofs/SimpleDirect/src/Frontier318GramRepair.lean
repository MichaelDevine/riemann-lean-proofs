/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import Frontier318Matrices
namespace Frontier318Finite
open Matrix FortyBoxCholesky
open scoped BigOperators
/-- A free integer factor and its exactly priced Gram. The repair is
strict because each integer diagonal exceeds the whole absolute offrow. -/
theorem integer_gram_repair (a l g : ZMat) (scale den : ℤ) (sp : 0<scale) (dp : 0<den)
    (sym : (toReal (rationalTable a den)).IsHermitian) (prod : g=l*l.transpose)
    (surplus : ∀i, 1+(∑ j:I,if i=j then 0 else |scale*a i j-den*g i j|)
          ≤ scale*a i i-den*g i i) : (toReal (rationalTable a den)).PosDef := by
  let w : RMat := ((scale:ℝ)*(den:ℝ)) • toReal (rationalTable a den)
  let v : RMat := (den:ℝ) • lift g
  have venc : v.PosSemidef := by
    have hg : (lift g).PosSemidef := by
      rw [prod,real_gram]
      exact Matrix.posSemidef_self_mul_conjTranspose _
    exact hg.smul (by exact_mod_cast dp.le)
  have ws : w.IsHermitian := by
    change (((scale:ℝ)*(den:ℝ)) • toReal (rationalTable a den)).conjTranspose = _
    rw [Matrix.conjTranspose_smul,sym.eq]
    simp [w]
  let r := w-v-1
  have rs : r.IsHermitian := (ws.sub venc.1).sub (by simp)
  have wp : ((scale:ℝ)*(den:ℝ))>0 := mul_pos (by exact_mod_cast sp) (by exact_mod_cast dp)
  have cell (i j:I) : (w-v) i j=((scale*a i j-den*g i j:ℤ):ℝ) := by
    change (scale:ℝ)*(den:ℝ)*(((a i j:ℤ):ℚ)/(den:ℚ):ℚ)-(den:ℝ)*(g i j:ℝ)=_
    push_cast
    field_simp [(by exact_mod_cast dp.ne' : (den:ℝ)≠0)]
  have rr (i j:I) : r i j=((scale*a i j-den*g i j:ℤ):ℝ)-(if i=j then 1 else 0) := by
    simp only [r,Matrix.sub_apply,Matrix.one_apply] at *
    exact congrArg (fun z=>z-(if i=j then (1:ℝ) else 0)) (cell i j)
  have rpos : r.PosSemidef := by
    apply FortyBoxSimpleRelease.diag_dominant r rs
    intro i
    have h : (1:ℝ)+(∑j:I,if i=j then (0:ℝ) else |((scale*a i j-den*g i j:ℤ):ℝ)|)
        ≤ ((scale*a i i-den*g i i:ℤ):ℝ) := by exact_mod_cast surplus i
    rw [rr,if_pos rfl]
    have eh (j:I) : (if i=j then (0:ℝ) else |r i j|)=
        (if i=j then (0:ℝ) else |((scale*a i j-den*g i j:ℤ):ℝ)|) := by
      by_cases d:i=j <;> simp [d,rr]
    simp_rw [eh]
    linarith
  have pos : (v+r+1).PosDef := Matrix.PosDef.one.posSemidef_add (venc.add rpos)
  have h : v+r+1=w := by change v+(w-v-1)+1=w; abel
  rw [h] at pos
  have pos' := pos.smul (inv_pos.mpr wp)
  change ((((scale:ℝ)*(den:ℝ))⁻¹) • (((scale:ℝ)*(den:ℝ)) • toReal (rationalTable a den))).PosDef at pos'
  rwa [smul_smul,inv_mul_cancel₀ wp.ne',one_smul] at pos'
end Frontier318Finite
