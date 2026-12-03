/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import JointFreeFrobenius
namespace FortyBoxJointSpectral
open BigOperators Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem scalar_frame (e : ι → ℝ) (b : Matrix ι ι ℝ) (c : ℝ) (q : ι → ℝ)
    (cov : ∀ i,c≤∑ j,(b i j)^2) (pos : ∀ j,0≤q j)
    (cost : ∀ j,(∑ i,(e i*b i j)^2)*(∑ i,(b i j)^2)≤(q j)^2) :
    c*(∑ i,|e i|)≤∑ j,q j := by
  have col (j : ι) : (∑ i,|e i| *(b i j)^2)≤q j := by
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |e i| *b i j) (fun i => b i j)
    simp only [←mul_assoc,mul_assoc,←sq,mul_pow,sq_abs] at cs
    have cc := cost j
    simp only [mul_pow] at cc
    nlinarith only [cs,cc,pos j,sq_nonneg ((∑ i,|e i| *(b i j)^2)-q j)]
  calc
    c*(∑ i,|e i|)=∑ i,|e i| *c := by rw [mul_comm,Finset.sum_mul]
    _ ≤ ∑ i,|e i| *(∑ j,(b i j)^2) := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (cov i) (abs_nonneg _))
    _ = ∑ j,∑ i,|e i| *(b i j)^2 := by simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ _ := Finset.sum_le_sum (fun j _ => col j)

private theorem star_col_diag (a : Matrix ι ι ℝ) (i : ι) :
    (star a*a) i i=∑ j,(a j i)^2 := by
  simp [Matrix.mul_apply,Matrix.star_eq_conjTranspose,pow_two]

theorem frame_charge (a v : Matrix ι ι ℝ) (ha : a.IsHermitian) (c : ℝ) (q : ι → ℝ)
    (hc : 0<c) (cover : (v*star v-c • (1:Matrix ι ι ℝ)).PosSemidef)
    (pos : ∀ i,0≤q i)
    (col : ∀ j,(∑ i,((a*v) i j)^2)*(∑ i,(v i j)^2)≤(q j)^2) :
    Budget a ((∑ j,q j)/c) := by
  let u : Matrix ι ι ℝ := ha.eigenvectorUnitary
  let b := star u*v
  let z := diagonal ha.eigenvalues*b
  have left : star u*u=1 := Unitary.coe_star_mul_self _
  have right : u*star u=1 := Unitary.coe_mul_star_self _
  have spec : a=u*diagonal ha.eigenvalues*star u := by
    simpa only [Unitary.conjStarAlgAut_apply,RCLike.ofReal_real_eq_id,Function.id_comp] using ha.spectral_theorem
  have hg := cover.conjTranspose_mul_mul_same u
  rw [←Matrix.star_eq_conjTranspose] at hg
  have bg : b*star b=star u*(v*star v)*u := by simp [b,star_mul,mul_assoc]
  have ident : star u*(v*star v-c • (1:Matrix ι ι ℝ))*u=b*star b-c • (1:Matrix ι ι ℝ) := by
    rw [bg,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,left]
  rw [ident] at hg
  have cov (i : ι) : c≤∑ j,(b i j)^2 := by
    have g := hg.diag_nonneg (i:=i)
    simpa [Matrix.sub_apply,Matrix.mul_apply,Matrix.star_eq_conjTranspose,pow_two,sub_nonneg] using g
  have orth (t : Matrix ι ι ℝ) : star (star u*t)*(star u*t)=star t*t := by
    rw [star_mul,star_star]
    calc
      _ = star t*(u*star u)*t := by simp only [mul_assoc]
      _ = _ := by rw [right,mul_one]
  have az : z=star u*(a*v) := by
    rw [spec]
    change diagonal ha.eigenvalues*(star u*v)=_
    calc
      _ = (star u*u)*diagonal ha.eigenvalues*(star u*v) := by rw [left,one_mul]
      _ = _ := by simp only [mul_assoc]
  have norm (t : Matrix ι ι ℝ) (i : ι) : (∑ j,((star u*t) j i)^2)=∑ j,(t j i)^2 := by
    rw [←star_col_diag,←star_col_diag,orth]
  have hz (i j : ι) : z i j=ha.eigenvalues i*b i j := Matrix.diagonal_mul _ _ _ _
  have cc (j : ι) : (∑ i,(ha.eigenvalues i*b i j)^2)*(∑ i,(b i j)^2)≤(q j)^2 := by
    simp_rw [←hz,az]
    change (∑ i,((star u*(a*v)) i j)^2)*(∑ i,((star u*v) i j)^2)≤_
    rw [norm,norm]
    exact col j
  apply Budget.of_eigenvalues a ha
  exact (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact scalar_frame _ b c q cov pos cc)
end FortyBoxJointSpectral
