/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Oriented mixed-bin pairings through degree two for the actual zero-index sum. -/
import OrdinaryHomogeneousPair
import OrdinaryScalarLetters
noncomputable section
open Distinct67 MeasureTheory
open scoped BigOperators
namespace FortyBoxPhysicalWords

def zeroK := Kern.single 0 (fun _ => 1)
def oneK (ψ : ℝ) (a : ℕ) := Kern.single 1 (fun u=>scaled ψ a (u 0))
def symT (ψ : ℝ) (a b : ℕ) (u : Fin 2→ℝ) :=
  scaled ψ a (u 0)*scaled ψ b (u 1)+scaled ψ b (u 0)*scaled ψ a (u 1)
def twoK (ψ : ℝ) (a b : ℕ) := Kern.single 2 (symT ψ a b)

theorem native_kernels (ψ : ℝ) (w : M40Ordinary.Word) :
    ((word w).kern.dilate ψ) = match w with
    | .empty => zeroK | .one a => oneK ψ a | .two a b => twoK ψ a b := by
  cases w with
  | empty =>
    ext d u
    by_cases h:d=0
    · subst d; simp [word,Word.kern,Kern.dilate,Kern.one_f,zeroK,WPB.WK.single_f_self]
    · simp [word,Word.kern,Kern.dilate,Kern.one_f,zeroK,WPB.WK.single_f_ne _ h,h]
  | one a =>
    rw [letter_kernel]
    ext d u
    by_cases h : d=1
    · subst d; simp [oneK,Kern.dilate,scaled,WPB.WK.single_f_self]
    · simp [oneK,Kern.dilate,WPB.WK.single_f_ne _ h]
  | two a b =>
    rw [pair_kernel]
    ext d u
    by_cases h : d=2
    · subst d; simp [twoK,Kern.dilate,scaled,symT,pairTaper,WPB.WK.single_f_self]; ring
    · simp [twoK,Kern.dilate,WPB.WK.single_f_ne _ h]

theorem pair00 : pairing zeroK zeroK = 1 := by
  rw [zeroK,homogeneous_pair]
  have e : Set.Ici (0:Fin 0→ℝ) = Set.univ := by ext x; simp [Set.mem_Ici]
  rw [e,setIntegral_univ,WPD.MMAux.integral_fin0]; simp

theorem pair01 {ψ : ℝ} (hψ : 0<ψ) (a : ℕ) :
    pairing zeroK (oneK ψ a) = -ψ*(M40Ordinary.deletionMoment a:ℝ) := by
  unfold zeroK oneK
  rw [adjacent_pair]
  simp only [Nat.zero_add,Fin.prod_univ_one,one_mul,Nat.factorial_zero,Nat.cast_one,inv_one,neg_one_mul]
  change -(∫ u in Set.Ici (0:Fin 1→ℝ), (∏ i,u i)*scaled ψ a (u 0)) = _
  rw [show (fun u : Fin 1→ℝ => (∏ i,u i)*scaled ψ a (u 0)) = (fun u => u 0*scaled ψ a (u 0)) by funext u; rw [Fin.prod_univ_one]]
  simpa only [density,neg_mul] using congrArg Neg.neg ((orth1 (density ψ a)).trans (scaled_deletion hψ a))

theorem pair02 (ψ : ℝ) (a b : ℕ) : pairing zeroK (twoK ψ a b)=0 :=
  JointMarginalMoments.separated_pairing _ _ (by decide) (by decide) (by decide)

theorem pair11 {ψ : ℝ} (hψ : 0<ψ) (a b : ℕ) : pairing (oneK ψ a) (oneK ψ b)=(nativeCov a b:ℝ) := by
  unfold oneK; rw [homogeneous_pair]
  simp only [Fin.prod_univ_one,Nat.factorial_one,Nat.cast_one,inv_one,one_mul,←mul_assoc]
  exact (orth1 (crossDensity ψ a b)).trans (scaled_cov hψ a b)

theorem pair12 {ψ : ℝ} (hψ : 0<ψ) (a b c : ℕ) :
    pairing (oneK ψ a) (twoK ψ b c) =
      -ψ*((nativeCov a b:ℝ)*(M40Ordinary.deletionMoment c:ℝ)+
        (nativeCov a c:ℝ)*(M40Ordinary.deletionMoment b:ℝ)) := by
  unfold oneK twoK
  rw [adjacent_pair]
  let B (i j : ℕ) := tensor2 (crossDensity ψ a i) (density ψ j)
  have intB (i j : ℕ) := tensor2_int (crossDensity_int hψ a i) (density_int hψ j)
  have e (u : Fin 2→ℝ) : (∏ i,u i)*(scaled ψ a (Fin.init u 0)*symT ψ b c u)=B b c u+B c b u := by
    change _*(scaled ψ a (u 0)*symT ψ b c u)=_
    simp [Fin.prod_univ_two,symT,B,tensor2,crossDensity,density]; ring
  simp_rw [e]
  rw [integral_add (intB b c) (intB c b)]
  simp only [B,tensor2_eval,scaled_cov hψ,scaled_deletion hψ,Nat.factorial_one,Nat.cast_one,inv_one]
  ring

theorem pair22 {ψ : ℝ} (hψ : 0<ψ) (a b c d : ℕ) :
    pairing (twoK ψ a b) (twoK ψ c d) =
      (nativeCov a c:ℝ)*(nativeCov b d:ℝ)+(nativeCov a d:ℝ)*(nativeCov b c:ℝ) := by
  unfold twoK; rw [homogeneous_pair]
  let B (i j k m : ℕ) := tensor2 (crossDensity ψ i j) (crossDensity ψ k m)
  have I (i j k m : ℕ) := tensor2_int (crossDensity_int hψ i j) (crossDensity_int hψ k m)
  have e (u : Fin 2→ℝ) : (∏ i,u i)*(symT ψ a b u*symT ψ c d u) =
      B a c b d u+B a d b c u+B b c a d u+B b d a c u := by
    simp [Fin.prod_univ_two,B,tensor2,crossDensity,symT]; ring
  simp_rw [e]
  rw [integral_add (f:=fun u => B a c b d u+B a d b c u+B b c a d u) (g:=B b d a c)
    (((I a c b d).add (I a d b c)).add (I b c a d)) (I b d a c),
    integral_add (f:=fun u => B a c b d u+B a d b c u) (g:=B b c a d)
    ((I a c b d).add (I a d b c)) (I b c a d),integral_add (f:=B a c b d) (g:=B a d b c) (I a c b d) (I a d b c)]
  simp only [B,tensor2_eval,scaled_cov hψ]
  norm_num <;> ring

#print axioms pair12
#print axioms pair22
end FortyBoxPhysicalWords
end
