/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Factorization of all ten-bin tensor integrals, including a missing coordinate. -/
import FrontierScalar
import OrdinaryHomogeneousPair
noncomputable section
open MeasureTheory Distinct67
open scoped BigOperators
namespace FrontierWords

def optional (p : ℝ) : Option ℕ → ℝ → ℝ
  | none => fun _ => 1
  | some a => scaled p a

def entry (p : ℚ) (a : Option ℕ) (b : ℕ) : ℚ :=
  match a with
  | none => p * deletion b
  | some c => covariance c b

def kernelFactor (p : ℝ) (a : Option ℕ) (b : ℕ) (x : ℝ) :=
  x * optional p a x * scaled p b x

theorem kernelFactor_int {p : ℚ} (hp : 0 < p) (a : Option ℕ) (b : ℕ) :
    Integrable (kernelFactor (p:ℝ) a b) := by
  have h : (0:ℝ)<(p:ℝ) := by exact_mod_cast hp
  cases a with
  | none =>
    have eq : kernelFactor (p:ℝ) none b = density (p:ℝ) b := by funext x; simp [kernelFactor,optional,density]
    rw [eq]; exact density_int h b
  | some c => exact cross_int h c b

theorem kernelFactor_eval {p : ℚ} (hp : 0 < p) (a : Option ℕ) (b : ℕ) :
    (∫ x in Set.Ici (0:ℝ), kernelFactor (p:ℝ) a b x) = (entry p a b:ℝ) := by
  have h : (0:ℝ)<(p:ℝ) := by exact_mod_cast hp
  cases a with
  | none => simpa [kernelFactor,optional,density,entry] using density_moment h b
  | some c => exact cross_moment h c b

private theorem orthant (n : ℕ) :
    (volume : Measure (Fin n → ℝ)).restrict (Set.Ici 0) =
    Measure.pi (fun _ : Fin n => (volume:Measure ℝ).restrict (Set.Ici 0)) := by
  have eq : Set.Ici (0 : Fin n → ℝ) = Set.univ.pi (fun _ : Fin n => Set.Ici (0:ℝ)) := by
    ext x; simp [Set.mem_Ici,Pi.le_def]
  rw [eq]; exact Measure.restrict_pi_pi _ _

def tensor {n : ℕ} (p : ℝ) (A : Fin n → Option ℕ) (B : Fin n → ℕ) (x : Fin n → ℝ) :=
  ∏ k, kernelFactor p (A k) (B k) (x k)

theorem tensor_int {n : ℕ} {p : ℚ} (hp : 0 < p) (A : Fin n → Option ℕ) (B : Fin n → ℕ) :
    IntegrableOn (tensor (p:ℝ) A B) (Set.Ici 0) := by
  unfold IntegrableOn tensor
  rw [orthant]
  exact Integrable.fintype_prod (fun i => (kernelFactor_int hp (A i) (B i)).restrict)

theorem tensor_eval {n : ℕ} {p : ℚ} (hp : 0 < p) (A : Fin n → Option ℕ) (B : Fin n → ℕ) :
    (∫ x in Set.Ici 0, tensor (p:ℝ) A B x) = ((∏ k, entry p (A k) (B k) : ℚ):ℝ) := by
  unfold tensor
  rw [orthant, integral_fintype_prod_eq_prod]
  push_cast
  exact Finset.prod_congr rfl fun k _ => kernelFactor_eval hp (A k) (B k)

def symLeft {n m : ℕ} (p : ℝ) (A : Fin m → Fin n → Option ℕ) (x : Fin n → ℝ) :=
  ∑ i, ∏ k, optional p (A i k) (x k)
def symRight {n m : ℕ} (p : ℝ) (A : Fin m → Fin n → ℕ) (x : Fin n → ℝ) :=
  ∑ i, ∏ k, scaled p (A i k) (x k)
def tensorGram {n m l : ℕ} (p : ℚ) (A : Fin m → Fin n → Option ℕ) (B : Fin l → Fin n → ℕ) :=
  ∑ i, ∑ j, ∏ k, entry p (A i k) (B j k)

theorem integral_gram {n m l : ℕ} {p : ℚ} (hp : 0 < p)
    (A : Fin m → Fin n → Option ℕ) (B : Fin l → Fin n → ℕ) :
    (∫ x in Set.Ici 0, (∏ k, x k) * (symLeft (p:ℝ) A x * symRight (p:ℝ) B x)) =
    (tensorGram p A B:ℝ) := by
  have expansion (x : Fin n → ℝ) : (∏ k, x k) *
      (symLeft (p:ℝ) A x * symRight (p:ℝ) B x) =
      ∑ i, ∑ j, tensor (p:ℝ) (A i) (B j) x := by
    simp only [symLeft,symRight,Finset.sum_mul,Finset.mul_sum,tensor,kernelFactor,Finset.prod_mul_distrib]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  simp_rw [expansion]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => tensor_int hp (A i) (B j)))]
  simp_rw [integral_finsetSum _ (fun j _ => tensor_int hp _ (B j)),tensor_eval hp]
  simp [tensorGram]

def sameGram {n m l : ℕ} (p : ℚ) (A : Fin m → Fin n → ℕ) (B : Fin l → Fin n → ℕ) :=
  (n.factorial:ℚ)⁻¹ * tensorGram p (fun i k => some (A i k)) B

theorem same_pair {n m l : ℕ} {p : ℚ} (hp : 0 < p)
    (A : Fin m → Fin n → ℕ) (B : Fin l → Fin n → ℕ) :
    pairing (Kern.single n (symRight (p:ℝ) A)) (Kern.single n (symRight (p:ℝ) B)) =
    (sameGram p A B:ℝ) := by
  rw [FortyBoxPhysicalWords.homogeneous_pair]
  have e := integral_gram hp (fun i k => some (A i k)) B
  change (∫ x in Set.Ici 0, (∏ k, x k)*(symRight (p:ℝ) A x * symRight (p:ℝ) B x)) = _ at e
  rw [e]; simp [sameGram]

def padded {n m : ℕ} (A : Fin m → Fin n → ℕ) (i : Fin m) : Fin (n+1) → Option ℕ :=
  Fin.lastCases none (fun k => some (A i k))

theorem pad_sym {n m : ℕ} (p : ℝ) (A : Fin m → Fin n → ℕ) (x : Fin (n+1) → ℝ) :
    symLeft p (padded A) x = symRight p A (Fin.init x) := by
  unfold symLeft symRight
  apply Finset.sum_congr rfl; intro i _
  rw [Fin.prod_univ_castSucc]
  simp [padded,optional,Fin.init]

def adjacentGram {n m l : ℕ} (p : ℚ) (A : Fin m → Fin n → ℕ) (B : Fin l → Fin (n+1) → ℕ) :=
  -(n.factorial:ℚ)⁻¹ * tensorGram p (padded A) B

theorem adjacent_pair {n m l : ℕ} {p : ℚ} (hp : 0 < p)
    (A : Fin m → Fin n → ℕ) (B : Fin l → Fin (n+1) → ℕ) :
    pairing (Kern.single n (symRight (p:ℝ) A)) (Kern.single (n+1) (symRight (p:ℝ) B)) =
    (adjacentGram p A B:ℝ) := by
  rw [FortyBoxPhysicalWords.adjacent_pair]
  simp_rw [← pad_sym]
  rw [integral_gram hp]; simp [adjacentGram]

end FrontierWords
end
