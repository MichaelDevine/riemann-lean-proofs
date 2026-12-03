/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import JointConjugateCharge
namespace FortyBoxJointSpectral
open BigOperators Matrix Polynomial Set
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

theorem sign_root (p : ℝ[X]) (l h : ℝ) (hl : l ≤ h) (hs : p.eval l*p.eval h < 0) :
    ∃ x∈Set.Icc l h,p.eval x=0 := by
  have hc := p.continuous.continuousOn (s:=Set.Icc l h)
  rcases mul_neg_iff.mp hs with hin|hin
  · exact (intermediate_value_Icc' hl hc) (show 0∈Set.Icc (p.eval h) (p.eval l) from ⟨hin.2.le,hin.1.le⟩)
  · exact (intermediate_value_Icc hl hc) (show 0∈Set.Icc (p.eval l) (p.eval h) from ⟨hin.1.le,hin.2.le⟩)

theorem sign_eigen (a : Matrix ι ι ℝ) (ha : a.IsHermitian) (l h : ℝ) (hl : l ≤ h)
    (hs : a.charpoly.eval l*a.charpoly.eval h < 0) : ∃ i,ha.eigenvalues i∈Set.Icc l h := by
  obtain ⟨x,hmem,hz⟩ := sign_root _ _ _ hl hs
  rw [ha.charpoly_eq,Polynomial.eval_prod,Finset.prod_eq_zero_iff] at hz
  obtain ⟨i,_,he⟩ := hz
  simp only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,RCLike.ofReal_real_eq_id,id_eq] at he
  exact ⟨i,sub_eq_zero.mp he ▸ hmem⟩

theorem disjoint_eigen (a : Matrix ι ι ℝ) (ha : a.IsHermitian) (l h : κ → ℝ)
    (hl : ∀ j,l j ≤ h j) (hs : ∀ j,a.charpoly.eval (l j)*a.charpoly.eval (h j) < 0)
    (sep : ∀ i j,i ≠ j → Disjoint (Set.Icc (l i) (h i)) (Set.Icc (l j) (h j))) :
    ∃ f : κ ↪ ι,∀ j,ha.eigenvalues (f j)∈Set.Icc (l j) (h j) := by
  classical
  choose f hf using fun i => sign_eigen a ha (l i) (h i) (hl i) (hs i)
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    have hh := Set.disjoint_left.mp (sep i j ne) (hf i)
    exact hh (e.symm ▸ hf j)
  exact ⟨⟨f,inj⟩,hf⟩

/-- Any unresolved eigenvalues, including a repeated cluster at zero, are
priced using the known second trace once the disjoint certified roots are removed. -/
theorem price_remaining (e : ι → ℝ) (I : Finset ι) (u l total rad : ℝ)
    (hu : (∑ i ∈ I,|e i|) ≤ u) (hl : l ≤ ∑ i ∈ I,(e i)^2)
    (ht : (∑ i,(e i)^2)=total) (hr : 0 ≤ rad)
    (hs : ((Finset.univ \ I).card:ℝ)*(total-l) ≤ rad^2) :
    (∑ i,|e i|) ≤ u+rad := by
  classical
  let J := Finset.univ \ I
  have decomp (f : ι → ℝ) : (∑ i ∈ J,f i)+(∑ i ∈ I,f i)=∑ i,f i :=
    Finset.sum_sdiff (Finset.subset_univ I)
  have cs := sq_sum_le_card_mul_sum_sq (s:=J) (f:=fun i => |e i|)
  simp only [sq_abs] at cs
  have s2 : (∑ i ∈ J,(e i)^2) ≤ total-l := by
    have d := decomp (fun i => (e i)^2)
    linarith
  have prod := mul_le_mul_of_nonneg_left s2 (show (0:ℝ) ≤ J.card by positivity)
  change (J.card:ℝ)*(total-l) ≤ rad^2 at hs
  have hj : (∑ i ∈ J,|e i|) ≤ rad := by
    nlinarith only [cs,prod,hs,hr,sq_nonneg ((∑ i ∈ J,|e i|)-rad)]
  have d := decomp (fun i => |e i|)
  linarith

end FortyBoxJointSpectral
