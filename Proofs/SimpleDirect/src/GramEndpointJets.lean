/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramElementaryJets
open Complex BHB.MTP
open scoped BigOperators Nat Real
noncomputable section
namespace FortyBoxGram.Physical
open Native

def coeffL (b : ℂ) : ℕ → ℂ | 0 => 1 | 1 => b | _+2 => 0
def coeffR (a c : ℂ) : ℕ → ℂ | 0 => 1 | 1 => a+c | 2 => a*c | _+3 => 0

private theorem end_forms (i : ℕ) (θ v : ℝ) :
    derivMon i θ v=(endpointCoef (i+1) i θ:ℂ)*(v:ℂ)^i ∧
    valMon i θ v=(endpointCoef (i+1) (i+1) θ:ℂ)*(v:ℂ)^(i+1) ∧
    primMon i θ v=(endpointCoef (i+1) (i+2) θ:ℂ)*(v:ℂ)^(i+2) := by
  by_cases ht : θ=0
  · subst θ; simp [derivMon,valMon,primMon,endpointCoef]
  have hθ : (θ:ℂ)≠0 := ofReal_ne_zero.mpr ht
  have hn : (i ! :ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero i
  have h1 : (i:ℂ)+1≠0 := by exact_mod_cast (by omega : i+1≠0)
  have h2 : (i:ℂ)+2≠0 := by exact_mod_cast (by omega : i+2≠0)
  unfold derivMon valMon primMon endpointCoef
  rw [show i+2=(i+1)+1 by omega]
  simp only [Nat.factorial_succ,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_natCast,Complex.ofReal_add,Nat.cast_mul,Nat.cast_succ,Complex.ofReal_one,show (i:ℂ)+1+1=(i:ℂ)+2 by ring]
  constructor
  · field_simp [hθ,hn,h1,h2] <;> ring
  constructor <;> field_simp [hθ,hn,h1,h2] <;> ring

private theorem cc_term {τ : ℝ} (hτ : 0<τ) (n m : ℕ) (b : ℂ) :
    cc τ n (fun z => b*z^m)=if n=m then b else 0 := by
  rw [cc_const_mul,CubicRays.cc_power τ hτ]
  split_ifs <;> simp

theorem endJet_left {τ : ℝ} (hτ : 0<τ) (n i : ℕ) (θ v : ℝ) (b : ℂ) :
    cc τ n (fun z => leftI i θ (b*z) v)=coeffL b n*(endpointCoef (i+1) (i+n) θ:ℂ)*(v:ℂ)^(i+n) := by
  let D := derivMon i θ v
  let V := valMon i θ v
  have he (z : ℂ) : leftI i θ (b*z) v=D*z^0+(b*V)*z^1 := by dsimp [leftI,D,V]; ring
  simp only [he]
  rw [cc_add hτ n (by fun_prop) (by fun_prop),cc_term hτ,cc_term hτ]
  obtain ⟨hD,hV,_⟩ := end_forms i θ v
  cases n with
  | zero => simp [coeffL,D,hD]
  | succ n => cases n with
    | zero => simp [coeffL,V,hV,mul_assoc]
    | succ n => simp [coeffL]

theorem endJet_right {τ : ℝ} (hτ : 0<τ) (n i : ℕ) (θ v : ℝ) (a c : ℂ) :
    cc τ n (fun z => rightI i θ (a*z) (c*z) v)=coeffR a c n*(endpointCoef (i+1) (i+n) θ:ℂ)*(v:ℂ)^(i+n) := by
  let D := derivMon i θ v
  let V := valMon i θ v
  let B := primMon i θ v
  have he (z : ℂ) : rightI i θ (a*z) (c*z) v=D*z^0+((a+c)*V)*z^1+(a*c*B)*z^2 := by
    dsimp [rightI,D,V,B]; ring
  simp only [he]
  rw [cc_add hτ n (by fun_prop) (by fun_prop),cc_add hτ n (by fun_prop) (by fun_prop),cc_term hτ,cc_term hτ,cc_term hτ]
  obtain ⟨hD,hV,hB⟩ := end_forms i θ v
  cases n with
  | zero => simp [coeffR,D,hD]
  | succ n => cases n with
    | zero => simp [coeffR,V,hV,mul_assoc]
    | succ n => cases n with
      | zero => simp [coeffR,B,hB,mul_assoc]
      | succ n => simp [coeffR]
end FortyBoxGram.Physical
end
