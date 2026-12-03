/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import ReleaseDominant
import ProceduralCholeskyBounds
noncomputable section
set_option maxHeartbeats 240000
namespace Frontier318Finite
open Matrix FortyBoxCholesky
open scoped BigOperators
abbrev I := Fin 318
abbrev RMat := Matrix I I ℝ
abbrev ZMat := Matrix I I ℤ

def lift (a : ZMat) : RMat := fun i j=>(a i j:ℝ)

theorem real_gram (a : ZMat) : lift (a*a.transpose)=lift a*(lift a).conjTranspose := by
  ext i j
  simp [lift,Matrix.mul_apply,Matrix.transpose_apply,Matrix.conjTranspose_apply]

theorem pivot_sq_lower (v : ℤ) (hc : 1 < pivot v) : (pivot v)^2 ≤ v := by
  have hv : 1<(Nat.sqrt v.toNat:ℤ) := by
    change 1 < max 1 (Nat.sqrt v.toNat:ℤ) at hc
    omega
  have sz : (Nat.sqrt v.toNat:ℤ)*(Nat.sqrt v.toNat:ℤ)≤(v.toNat:ℤ) := by exact_mod_cast Nat.sqrt_le v.toNat
  have pos : 0 ≤ v := by
    by_contra! nh
    have hz : v.toNat=0 := Int.toNat_of_nonpos nh.le
    norm_num [hz] at hv
  rw [Int.toNat_of_nonneg pos] at sz
  simpa [pivot,max_eq_right hv.le,pow_two] using sz

/-- Verifying 318 bounded, unclamped pivots suffices to cover all 101,124 signed
residual entries. The nearest-integer recurrence controls off-diagonal errors. -/
theorem positive_of_trial (m : RMat) (a : ZMat) (hs : m.IsHermitian)
    (rounded : ∀ i j,|m i j-(a i j+(if i=j then (2:ℝ)^142 else 0))|≤1)
    (bounds : ∀ j,1 < lower a j j ∧ lower a j j < (2:ℤ)^100) : m.PosDef := by
  let l:=lower a
  let g:=lift (l*l.transpose)
  let r:=m-g-1
  have gpos : g.PosSemidef := by
    change (lift (l*l.transpose)).PosSemidef
    rw [real_gram]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  have rs : r.IsHermitian := (hs.sub gpos.1).sub (by simp)
  have val (i j : I) : r i j=m i j-((l*l.transpose) i j:ℝ)-(if i=j then 1 else 0) := by
    simp [r,g,lift,Matrix.one_apply]
  have off (i j : I) (h : j < i) : |r i j| ≤ 2^100+1 := by
    have hn := off_residual a i j h
    have h1 : |((l*l.transpose) i j:ℝ)-(a i j:ℝ)|≤(2:ℝ)^100 := by
      exact_mod_cast hn.trans (bounds j).2.le
    have h2:=rounded i j
    rw [val,if_neg (ne_of_gt h),sub_zero]
    rw [if_neg (ne_of_gt h),add_zero] at h2
    calc
      |m i j-((l*l.transpose) i j:ℝ)| ≤ |m i j-(a i j:ℝ)|+|(a i j:ℝ)-((l*l.transpose) i j:ℝ)| := abs_sub_le _ _ _
      _ ≤ _ := by rw [abs_sub_comm (a i j:ℝ)]; linarith
  have dg (i:I) : (2:ℝ)^142-2≤r i i := by
    have eq := FortyBoxCholesky.diagonal a i
    have hi := (bounds i).1
    rw [eq] at hi
    have hi2:=pivot_sq_lower _ hi
    rw [←eq] at hi2
    have hInt : (l*l.transpose) i i≤a i i := by
      rw [gram_cell]
      linarith [hi2]
    have hr : ((l*l.transpose) i i:ℝ)≤a i i := by exact_mod_cast hInt
    have h2:=rounded i i
    rw [if_pos rfl] at h2
    rw [val,if_pos rfl]
    linarith [(abs_le.mp h2).1]
  have rp : r.PosSemidef := by
    apply FortyBoxSimpleRelease.diag_dominant r rs
    intro i
    calc
      _ ≤ ∑ _j:I, ((2:ℝ)^100+1) := by
        apply Finset.sum_le_sum; intro j _
        rcases lt_trichotomy i j with lt|eq|gt
        · rw [if_neg lt.ne,show r i j=r j i by simpa using rs.apply j i]; exact off j i lt
        · rw [if_pos eq]; positivity
        · rw [if_neg gt.ne']; exact off i j gt
      _ ≤ (2:ℝ)^142-2 := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        norm_num
      _ ≤ _ := dg i
  have out : (g+r+1).PosDef := (Matrix.PosDef.one).posSemidef_add (gpos.add rp)
  have eq : g+r+1=m := by
    change g+(m-g-1)+1=m
    abel
  rw [eq] at out
  exact out
end Frontier318Finite
end
