/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Shared labelled prime subset, evaluated before external integration. -/
import FrontierMarkedRadial
import FrontierMaskIntegral
noncomputable section
open Distinct67 Polynomial FortyBoxMarked FortyBoxMarked.Mixed Distinct67.WPD.MMAux FrontierMixedTable
open scoped BigOperators
namespace FrontierCubature

def markSum {d:ℕ} (s:Fin d→Bool) (t:Fin d→ℝ) (p:ℕ):ℝ:=∑i,if s i then (t i)^p else 0
def cap {d:ℕ} (s:Fin d→Bool) (j:ℕ) (t:Fin d→ℝ):ℝ:=2^j*ramp j (1/2) (active s t)

def realPart {d:ℕ} (l:Label) (j:ℕ) (s:Fin d→Bool) (t:Fin d→ℝ):ℝ:=
  let v:=(FrontierWords.psi:ℝ)*markSum (fun i=>!s i) t 1
  let z:=(FrontierWords.psi:ℝ)^2*markSum (fun i=>!s i) t 2
  let H:=fun k:ℕ=>(FrontierWords.psi:ℝ)^k*markSum s t k
  let f:=(1-v)^2/2-z
  let h:=1-v
  let base:=f*cap s j t + h*(radial 0 j:ℝ)*cap s (0+j+1) t
  let one:=fun a:ℕ=>h*(radial (a+1) j:ℝ)*cap s ((a+1)+j+1) t-
      ((a:ℚ)/(2*((a:ℚ)+2)):ℚ)*(radial (a+2) j:ℝ)*cap s ((a+2)+j+1) t
  match l with
  | .empty=>base
  | .one a=>H (a+1)*base+one a
  | .two a b=>(H (a+1)*H (b+1)-H ((a+1)+(b+1)))*base+H (a+1)*one b+H (b+1)*one a+
      (beta (a+1) (b+1):ℝ)*(radial (a+b+3) j:ℝ)*cap s ((a+b+3)+j+1) t

theorem radial_zero (j:ℕ):radial 0 j=θ/((j:ℚ)+1):=by
  unfold radial beta
  simp only [zero_add,pow_one,Nat.factorial_zero,Nat.cast_one,one_mul,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp <;> norm_num

theorem scaled_mark {d:ℕ} (S:Finset (Fin d)) (t:Fin d→ℝ) (p:ℕ) :
    FortyBoxMarked.Mixed.shared S (fun i=>(FrontierWords.psi:ℝ)*t i) p=(FrontierWords.psi:ℝ)^p*markSum (fun i=>decide (i∈S)) t p := by
  unfold FortyBoxMarked.Mixed.shared markSum
  simp only [decide_eq_true_eq,Finset.sum_ite_mem,Finset.univ_inter,mul_pow,Finset.mul_sum]

theorem scaled_cap {d:ℕ} (S:Finset (Fin d)) (t:Fin d→ℝ) (j:ℕ) (hj:0<j) :
    cutoffPower (θ:ℝ) (FortyBoxMarked.Mixed.shared S (fun i=>(FrontierWords.psi:ℝ)*t i) 1) j =
      cap (fun i=>decide (i∈S)) j t := by
  rw [scaled_mark,pow_one]
  let s:=fun i=>decide (i∈S)
  have A:markSum s t 1=active s t:=by simp [markSum,active]
  change cutoffPower (θ:ℝ) ((FrontierWords.psi:ℝ)*markSum s t 1) j=_
  rw [A]
  have hp:0<(FrontierWords.psi:ℝ):=by norm_num [FrontierWords.psi]
  have ht:(θ:ℝ)=(FrontierWords.psi:ℝ)/2:=by norm_num [θ]
  have iff':((FrontierWords.psi:ℝ)*active s t≤(θ:ℝ))↔active s t≤1/2:=by rw [ht];constructor <;> intro h <;> nlinarith
  rw [cutoffPower,cap,ramp,if_congr iff' rfl rfl]
  by_cases h:active s t≤1/2
  · rw [if_pos h,max_eq_left (sub_nonneg.mpr h),←mul_pow,ht]
    congr 1;field_simp <;> ring
  · rw [if_neg h,max_eq_right (sub_nonpos.mpr (le_of_not_ge h)),zero_pow hj.ne',mul_zero]

theorem part_agrees {d:ℕ} (l:Label) (n:ℕ) (S:Finset (Fin d)) (t:Fin d→ℝ) (ht:∀i,0≤t i):
    (∑ i:Fin 4,(allocations l (FortyBoxMarked.Mixed.shared S (fun i=>(FrontierWords.psi:ℝ)*t i)) i).2*
      FrontierMarked.computedFree θ (allocations l (FortyBoxMarked.Mixed.shared S (fun i=>(FrontierWords.psi:ℝ)*t i)) i).1 n
        (FortyBoxMarked.Mixed.shared S (fun i=>(FrontierWords.psi:ℝ)*t i) 1) (FortyBoxMarked.Mixed.shared Sᶜ (fun i=>(FrontierWords.psi:ℝ)*t i) 1)
        (FortyBoxMarked.Mixed.shared Sᶜ (fun i=>(FrontierWords.psi:ℝ)*t i) 2))=
    realPart l (n+1) (fun i=>decide (i∈S)) t := by
  let u:=fun i=>(FrontierWords.psi:ℝ)*t i
  have hθ:0<(θ:ℝ):=by norm_num [θ,FrontierWords.psi]
  have hs:0 ≤ FortyBoxMarked.Mixed.shared S u 1:=Finset.sum_nonneg fun i _=>pow_nonneg (mul_nonneg (by norm_num [FrontierWords.psi]) (ht i)) _
  have P : Pc (X^(n+1)) (θ:ℝ) (FortyBoxMarked.Mixed.shared S u 1)=cutoffPower (θ:ℝ) (FortyBoxMarked.Mixed.shared S u 1) (n+1):=by
    rw [←Pc_eq (by simp) hθ hs];simp [Ptilde,cutoffPower,hs]
  have P' := P.trans (scaled_cap S t (n+1) (by omega))
  have B (a b:ℕ):(beta a b:ℝ)=FortyBoxMixedMoments.betaCoef a b:=by
    simp [beta,FortyBoxMixedMoments.betaCoef]
  have D (k:ℕ):FrontierMarked.nativeFree θ n (FortyBoxMarked.Mixed.shared S u 1) k=
      (radial k (n+1):ℝ)*cap (fun i=>decide (i∈S)) (k+(n+1)+1) t:=by
    unfold FrontierMarked.nativeFree
    rw [scaled_cap S t _ (by omega)]
    simp [radial,B]
  have O : (fun i=>decide (i∈Sᶜ))=(fun i=>!decide (i∈S)):=by funext i;simp
  change (∑ i:Fin 4,(allocations l (FortyBoxMarked.Mixed.shared S u) i).2*
      FrontierMarked.computedFree θ (allocations l (FortyBoxMarked.Mixed.shared S u) i).1 n (FortyBoxMarked.Mixed.shared S u 1) (FortyBoxMarked.Mixed.shared Sᶜ u 1)
        (FortyBoxMarked.Mixed.shared Sᶜ u 2))=_
  cases l <;> simp only [allocations,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Fin.succ_zero_eq_one,FrontierMarked.computedFree,P',D,realPart] <;>
    simp only [u,scaled_cap S t (n+1) (by omega),scaled_mark,O,pow_one,B,Rat.cast_div,Rat.cast_mul,Rat.cast_add,
      Rat.cast_ofNat,Rat.cast_natCast] <;> simp <;> ring

#print axioms part_agrees
end FrontierCubature
end
