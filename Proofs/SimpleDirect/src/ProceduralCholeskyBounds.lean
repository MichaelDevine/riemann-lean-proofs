/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Local error of the exact integer Cholesky recurrence, including clamped pivots. -/
import ProceduralCholesky
noncomputable section
open scoped BigOperators
namespace FortyBoxCholesky
open FortyBoxRitzInt FortyBoxRitzSound

theorem finite_prefix {n : ℕ} (j : Fin n) (f : Fin n→ℤ) (hz : ∀ k,j<k→f k=0) :
    (∑ k,f k)=(∑ k:Fin j.val,f ⟨k.val,lt_trans k.isLt j.isLt⟩)+f j := by
  let g := fun k : ℕ=>if h:k<n then f ⟨k,h⟩ else 0
  have e (k : Fin n) : g k=f k := by simp [g,k.isLt]
  have e' (k : Fin j.val) : g k=f ⟨k.val,lt_trans k.isLt j.isLt⟩ := by
    simp [g,lt_trans k.isLt j.isLt]
  have small : (∑ k∈Finset.range (j.val+1),g k)=∑ k∈Finset.range n,g k := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k hk hw
    have hk':k<n := Finset.mem_range.mp hk
    have h' : ¬ k<j.val+1 := by simpa using hw
    have hg : j.val<k := by omega
    simp only [g,dif_pos hk',hz ⟨k,hk'⟩ hg]
  rw [Finset.sum_range_succ,Finset.sum_range,Finset.sum_range] at small
  simpa only [e,e',show g j.val=f j from e j] using small.symm

theorem gram_cell {n : ℕ} (a : IMat n) (i j : Fin n) :
    (lower a*(lower a).transpose) i j=dotBefore (lower a) i j+lower a i j*lower a j j := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  apply finite_prefix
  intro k hk; rw [triangular a j k hk,mul_zero]

theorem under_pivot (v : ℤ) : v ≤ (pivot v)^2+2*pivot v := by
  have h := Nat.lt_succ_sqrt v.toNat
  have h' : (v.toNat:ℤ)<((Nat.sqrt v.toNat:ℤ)+1)*((Nat.sqrt v.toNat:ℤ)+1) := by
    exact_mod_cast h
  have e : (Nat.sqrt v.toNat:ℤ)≤pivot v := le_max_right _ _
  have hn : 0≤(Nat.sqrt v.toNat:ℤ) := by positivity
  have pos : v≤(v.toNat:ℤ) := by omega
  nlinarith only [h',e,hn,pos,mul_self_le_mul_self hn e]

theorem cap_pivot (v cap : ℤ) (h : v≤cap^2) (hp : 1≤cap) : pivot v≤cap := by
  change max 1 (Nat.sqrt v.toNat:ℤ)≤cap
  apply max_le hp
  have hc : (v.toNat:ℤ)≤cap^2 := by
    have := sq_nonneg cap
    omega
  have h' : (Nat.sqrt v.toNat:ℤ)*(Nat.sqrt v.toNat:ℤ)≤(v.toNat:ℤ) := by exact_mod_cast Nat.sqrt_le v.toNat
  have he : 0≤(Nat.sqrt v.toNat:ℤ) := by positivity
  nlinarith only [h',hc,he,hp]

theorem diag_cap {n : ℕ} (a : IMat n) (j : Fin n) (p : ℤ) (hp : 1≤p) (h : a j j≤p^2) :
    lower a j j≤p := by
  rw [diagonal]; apply cap_pivot _ _ _ hp
  have non : 0≤dotBefore (lower a) j j := Finset.sum_nonneg fun k _=>mul_self_nonneg _
  omega

theorem off_residual {n : ℕ} (a : IMat n) (i j : Fin n) (h : j < i) :
    |(lower a*(lower a).transpose) i j-a i j|≤lower a j j := by
  have cell : lower a i j=nearest (a i j-dotBefore (lower a) i j) (lower a j j) := by
    rw [formula,if_neg (not_lt_of_gt h),if_neg (ne_of_gt h),←diagonal]
  have he:=nearest_error (a i j-dotBefore (lower a) i j) (lower a j j) (pos a j)
  rw [gram_cell,cell]
  apply abs_le.mpr
  rcases abs_le.mp he with ⟨hl,hh⟩
  constructor <;> nlinarith only [hl,hh,(pos a j).le]

theorem diag_residual {n : ℕ} (a : IMat n) (j : Fin n) :
    -(2*lower a j j)≤(lower a*(lower a).transpose) j j-a j j := by
  have he:=under_pivot (a j j-dotBefore (lower a) j j)
  rw [←diagonal] at he
  rw [gram_cell]
  nlinarith only [he]

#print axioms off_residual
#print axioms diag_residual
end FortyBoxCholesky
end
