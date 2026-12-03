/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import JointFrameCharge
namespace FortyBoxJointSpectral
open BigOperators Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem mask_start (s o e y z : Matrix ι ι ℝ)
    (ys : 0≤(y*s).trace) (zr : 0≤(z*(o-s)).trace) :
    ((e+z-y)*s).trace-(z*o).trace ≤ (e*s).trace := by
  rw [mul_sub,Matrix.trace_sub] at zr
  rw [sub_mul,add_mul,Matrix.trace_sub,Matrix.trace_add]
  linarith

theorem positive_trace_pair (a b : Matrix ι ι ℝ) (ha : a.PosSemidef) (hb : b.PosSemidef) :
    0≤(a*b).trace := by
  let h := ha.isHermitian
  let u : Matrix ι ι ℝ := h.eigenvectorUnitary
  have hg := hb.conjTranspose_mul_mul_same u
  rw [←Matrix.star_eq_conjTranspose] at hg
  have spec : a=u*diagonal h.eigenvalues*star u := by
    simpa only [Unitary.conjStarAlgAut_apply,RCLike.ofReal_real_eq_id,Function.id_comp] using h.spectral_theorem
  have tr : (a*b).trace=(diagonal h.eigenvalues*(star u*b*u)).trace := by
    conv_lhs => rw [spec]
    simp only [mul_assoc]
    rw [Matrix.trace_mul_comm u]
    simp only [mul_assoc]
  rw [tr]
  unfold Matrix.trace
  apply Finset.sum_nonneg
  intro i _
  change 0≤(diagonal h.eigenvalues*(star u*b*u)) i i
  rw [Matrix.diagonal_mul]
  exact mul_nonneg ((h.posSemidef_iff_eigenvalues_nonneg).mp ha i) (hg.diag_nonneg (i:=i))

theorem rounding_trace (s o k ka : Matrix ι ι ℝ) (delta : ℝ) (dp : 0≤delta)
    (ss : s.PosSemidef) (os : (o-s).PosSemidef)
    (kr : (ka-k+delta • (1:Matrix ι ι ℝ)).PosSemidef) :
    (k*s).trace-delta*o.trace ≤ (ka*s).trace := by
  have t := positive_trace_pair _ _ kr ss
  have tr := os.trace_nonneg
  rw [Matrix.trace_sub] at tr
  rw [add_mul,sub_mul,Matrix.trace_add,Matrix.trace_sub,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul] at t
  change 0≤(ka*s).trace-(k*s).trace+delta*s.trace at t
  nlinarith only [t,mul_nonneg dp tr]

theorem pull_budget (k m l r : Matrix ι ι ℝ) (cost : ℝ) (rl : r*l=1) (lr : l*r=1)
    (hp : (l*star l+m).PosSemidef) (hn : (l*star l-m).PosSemidef)
    (cc : Budget (star l*k*l) cost) : -cost≤(k*m).trace := by
  let d := r*m*star r
  have unit : r*(l*star l)*star r=1 := by
    calc
      _=(r*l)*star (r*l) := by simp [mul_assoc]
      _=_ := by rw [rl,star_one,one_mul]
  have sp := hp.mul_mul_conjTranspose_same r
  have sn := hn.mul_mul_conjTranspose_same r
  rw [←Matrix.star_eq_conjTranspose] at sp sn
  simp only [mul_add,add_mul,mul_sub,sub_mul,mul_one,unit] at sp sn
  have h := cc d sp sn
  have shr : star r*star l=(1:Matrix ι ι ℝ) := by rw [←star_mul,lr,star_one]
  have fact : (star l*k*l)*d=(star l*k*m)*star r := by
    unfold d
    calc
      _ = ((star l*k)*(l*r)*m)*star r := by simp only [mul_assoc]
      _ = _ := by rw [lr,mul_one]
  rw [fact,Matrix.trace_mul_comm] at h
  have re : star r*(star l*k*m)=k*m := by
    calc
      _=(star r*star l)*k*m := by simp only [mul_assoc]
      _=_ := by rw [shr,one_mul]
  rwa [re] at h

/-- Free simple Gram S, guarded total and detector Gram O,H. The first
hypothesis is precisely the two localized masks after structural rounding. -/
theorem free_S_price (s o h k l r t : Matrix ι ι ℝ) (p z kpen nuclear eps : ℝ)
    (masked : (k*s).trace-z-kpen≤p)
    (lower : (s-h).PosSemidef) (upper : (o-s).PosSemidef)
    (ch : (l*star l-(o-h)).PosSemidef) (rl : r*l=1) (lr : l*r=1)
    (charge : Budget t nuclear)
    (round : (∑ i,∑ j,|(star l*k*l-t) i j|)≤eps) :
    (k*(o+h)).trace/2-z-kpen-(nuclear+eps)/2≤p := by
  obtain ⟨hp,hn⟩ := loewner h s o (l*star l) lower upper ch
  have bc := Budget.add_error t (star l*k*l-t) nuclear eps charge round
  rw [add_sub_cancel] at bc
  have pr := pull_budget k (s+s-o-h) l r (nuclear+eps) rl lr hp hn bc
  simp only [mul_add,mul_sub,Matrix.trace_add,Matrix.trace_sub] at pr ⊢
  linarith
end FortyBoxJointSpectral
