/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Physical linear combinations and their real zero-index moments. -/
import MixedWitnessRH
import OrdinaryActualTable
noncomputable section
open Distinct67 Polynomial
open scoped BigOperators
namespace FortyBoxProjection
open FortyBoxPhysicalWords FortyBoxMarked.Mixed
abbrev Field := ℝ → ℂ → ℂ
def dot (V W : Field) (T : ℝ) (z : ℂ) := (V T z*star (W T z)).re
def lin {I : Type*} [Fintype I] (v : I→ℝ) (W : I→Field) : Field := fun T z=>∑ i,(v i:ℂ)*W i T z
def form {I J : Type*} [Fintype I] [Fintype J] (a : I→ℝ) (G : I→J→ℝ) (b : J→ℝ) :=
  ∑ i,∑ j,a i*b j*G i j

theorem dot_symm (X Y : Field) : dot X Y=dot Y X := by
  funext T z; simp [dot,Complex.mul_re]; ring

theorem dot_lin_left {I : Type*} [Fintype I] (a : I→ℝ) (X : I→Field) (Y : Field) (T : ℝ) (z : ℂ) :
    dot (lin a X) Y T z=∑ i, a i*dot (X i) Y T z := by
  simp only [dot,lin,Finset.sum_mul,Complex.re_sum,mul_assoc,Complex.re_ofReal_mul]

theorem dot_lin {I J : Type*} [Fintype I] [Fintype J] (a : I→ℝ) (b : J→ℝ) (X : I→Field) (Y : J→Field)
    (T : ℝ) (z : ℂ) : dot (lin a X) (lin b Y) T z=form a (fun i j=>dot (X i) (Y j) T z) b := by
  rw [dot_lin_left]
  unfold form
  apply Finset.sum_congr rfl
  intro i _
  rw [dot_symm (X i),dot_lin_left,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [dot_symm (Y j),mul_assoc]

theorem lin_moment {I J : Type*} [Fintype I] [Fintype J] (w : TMA.HeightWeight)
    (a : I→ℝ) (b : J→ℝ) (X : I→Field) (Y : J→Field) (G : I→J→ℝ)
    (h : ∀ i j, MomentLimit w (dot (X i) (Y j)) (G i j)) :
    MomentLimit w (dot (lin a X) (lin b Y)) (form a G b) := by
  have H := MomentLimit.sum Finset.univ fun i _ => MomentLimit.sum Finset.univ fun j _ =>
    (h i j).const_mul (a i*b j)
  apply H.congr
  intro T z
  exact (dot_lin a b X Y T z).symm

theorem left_lin {I : Type*} [Fintype I] (w : TMA.HeightWeight)
    (a : I→ℝ) (X : I→Field) (Y : Field) (g : I→ℝ)
    (h : ∀ i, MomentLimit w (dot (X i) Y) (g i)) :
    MomentLimit w (dot (lin a X) Y) (∑ i, a i*g i) := by
  have H:=MomentLimit.sum Finset.univ (fun i _=>(h i).const_mul (a i))
  apply H.congr; intro T z
  simp only [dot,lin,Finset.sum_mul,Complex.re_sum,mul_assoc,Complex.re_ofReal_mul]

def W (k : M40FullTable.N) : Field := fun T z => (word (M40FullTable.word k)).eval (M40Ordinary.psi:ℝ) T z
def D := selectedDetector

def Ctab (j : M40FullTable.J) (k : M40FullTable.N) := (M40FullTable.C j k:ℝ)
def Gtab (i j : M40FullTable.J) := (M40FullTable.G i j:ℝ)
def Otab (i j : M40FullTable.N) := (M40FullTable.O i j:ℝ)

theorem simple_low (v : M40FullTable.J→ℝ) (T : ℝ) (z : Zeta23.zetaZeroConfig.carrier)
    (hm : Zeta23.zeroMult z≠1) : lin v D T z=0 := by
  simp [lin,D,selectedDetector,vanishes_on_repeats _ _ _ _ z hm]

theorem low_word (rh : RiemannHypothesis) (wt : BHB.Weight) (d : M40FullTable.J→ℝ) (p : M40FullTable.N→ℝ) :
    MomentLimit wt.toHeightWeight (dot (lin d D) (lin p W)) (form d Ctab p) :=
  lin_moment _ _ _ _ _ _ (selected_mixed_RH rh wt)

theorem word_word (rh : RiemannHypothesis) (wt : TMA.HeightWeight) (p q : M40FullTable.N→ℝ) :
    MomentLimit wt (dot (lin p W) (lin q W)) (form p Otab q) :=
  lin_moment _ _ _ _ _ _ (selected_ordinary_RH rh wt)

#print axioms low_word
end FortyBoxProjection
end
