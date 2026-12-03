/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Exact linear evaluation of rational rectangular monomial prices. -/
import FrontierSubsetSymbols
noncomputable section
open MeasureTheory FrontierMixedTable
open scoped BigOperators
namespace FrontierCubature

structure Term (d:ℕ) where
  coef : ℚ
  degree : ℕ
  powers : Fin d→ℕ

def Term.int {d:ℕ} (v:Term d) (c:Fin d→ℕ) (s:Fin d→Bool) :=
  v.coef*(spectators d c v.powers s*FrontierMixedTable.trunc (selected d c v.powers s) (v.degree+1))
def Term.val {d:ℕ} (v:Term d) (s:Fin d→Bool) (t:Fin d→ℝ) :=
  (v.coef:ℝ)*(mon v.powers t*cap s (v.degree+1) t)
theorem term_cont {d:ℕ} (v:Term d) (s:Fin d→Bool):Continuous (v.val s):=by
  have activeCont:Continuous (active s):=continuous_finsetSum _ fun i _=>by
    by_cases h:s i=true <;> simp [h] <;> fun_prop
  unfold Term.val mon cap ramp
  fun_prop (disch:=assumption)

theorem rectangle_plain {d:ℕ} (c:Fin d→ℕ) (F:(Fin d→ℝ)→ℝ) (h:Continuous F):
    rectangle d c F=∫ u,cells 1 c u*F u:=by
  simpa only [one_mul] using (product_dilate (ψ:=1) zero_lt_one c F h).symm

theorem rectangle_add {d:ℕ} (c:Fin d→ℕ) (f g:(Fin d→ℝ)→ℝ) (hf:Continuous f) (hg:Continuous g):
    rectangle d c (fun u=>f u+g u)=rectangle d c f+rectangle d c g := by
  rw [rectangle_plain c (fun u=>f u+g u) (hf.add hg),rectangle_plain _ _ hf,rectangle_plain _ _ hg,
    ←integral_add (cells_integrable zero_lt_one c hf) (cells_integrable zero_lt_one c hg)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x=>mul_add _ _ _

def termValues {d:ℕ} (ts:List (Term d)) (s:Fin d→Bool) (t:Fin d→ℝ) :=
  (ts.map fun a=>a.val s t).sum
def termPrices {d:ℕ} (ts:List (Term d)) (c:Fin d→ℕ) (s:Fin d→Bool) :=
  (ts.map fun a=>a.int c s).sum
theorem values_cont {d:ℕ} (ts:List (Term d)) (s:Fin d→Bool):Continuous (termValues ts s):=by
  induction ts with
  | nil=>change Continuous (fun _ : Fin d→ℝ=>(0:ℝ)); simpa using (continuous_const : Continuous (fun _ : Fin d→ℝ=>(0:ℝ)))
  | cons a as ih=>change Continuous (fun t=>a.val s t+termValues as s t); exact (term_cont a s).add ih

theorem integral_terms {d:ℕ} (c:Fin d→ℕ) (s:Fin d→Bool) (ts:List (Term d)):
    rectangle d c (termValues ts s)=(termPrices ts c s:ℝ):=by
  induction ts with
  | nil=>
    have z:termValues ([]:List (Term d)) s=(fun _=>0):=by funext; rfl
    rw [z,rectangle_plain _ _ continuous_const];simp [termPrices]
  | cons a as ih=>
    have e:termValues (a::as) s=fun u=>a.val s u+termValues as s u:=by funext; rfl
    rw [e,rectangle_add _ _ _ (term_cont _ _) (values_cont _ _),ih]
    change rectangle d c (fun u=>(a.coef:ℝ)*(mon a.powers u*cap s (a.degree+1) u))+_=_
    rw [rectangle_scale,show rectangle d c (fun u=>mon a.powers u*cap s (a.degree+1) u)= _ from atom_integral c a.powers s _ (Nat.zero_lt_succ _)]
    simp [termPrices,Term.int]
#print axioms integral_terms
end FrontierCubature
end
