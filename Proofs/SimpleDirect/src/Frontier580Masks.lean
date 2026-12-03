/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Every admissible list of degree-four localizer blocks (FHLF2, LF3, VB4) scatters to a
   580 by 580 matrix with nonnegative simple and repeat zero-index means under RH.
   Degree-four companion of `FrontierCutPos` and `FrontierStructuralMasks`, for arbitrary block
   lists and any integer scale `D` of the factor rows. The vanishing-box blocks are pointwise sums
   of squares for any column family; the Hermitian localizer blocks use `Frontier318.localized`
   unchanged, because all their column words have at most three letters. -/
import FrontierLocalizer
import Frontier580BankForms
import FrontierQuarticBV
noncomputable section
open Distinct67 MeasureTheory Filter Topology FrontierWords
open scoped BigOperators
namespace Frontier580
open Frontier318 (RawWord Pair Term Column sample weighted interpret value field word_value lfTerms
  cutTerms flag mu uGram localized)
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

/-! ### Gram weights as sums over factor rows -/

def rowCoeff (D : ℕ) (u:Rows) (r:Fin u.size) (i:ℕ) : ℚ := (coord u r.val i:ℚ)/(D:ℚ)

theorem gramAt_sum {n:ℕ} (D : ℕ) (u:Rows) (i j : Fin n) : gramAt D u i.val j.val =
    uGram (fun (r:Fin u.size) (k:Fin n)=>rowCoeff D u r k.val) i j := by
  have eq : (u.map (fun r=>(r[i.val]?.getD 0)*(r[j.val]?.getD 0))).sum=
      ∑ r:Fin u.size,coord u r.val i.val*coord u r.val j.val := by
    rw [←Array.sum_toList,Array.toList_map,←List.sum_ofFn]
    apply congrArg List.sum
    apply List.ext_getElem
    · simp
    · intro k h h'
      have hr : k < u.size := by simpa using h'
      simp [coord,hr,Array.getElem?_eq_getElem]
  unfold gramAt uGram rowCoeff
  rw [eq]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r _; ring

/-! ### The vanishing-box form is a pointwise sum of squares, for any column family -/

theorem cut_value (L : ℕ→ℂ) (p q:Pair) :
    interpret L (cutTerms p q)=sample L p*star (sample L q) := by
  simp [interpret,cutTerms,weighted,sample,value]; ring

theorem kernel_square {ι κ : Type} [Fintype ι] [Fintype κ] (a : κ → ι → ℚ) (x : ι→ℂ) :
    0 ≤ ∑ i,∑ j,(uGram a i j:ℝ)*(x i*star (x j)).re := by
  let f:=fun (r:κ) (i:ι) (j:ι)=>(a r i:ℝ)*(a r j:ℝ)*(x i*star (x j)).re
  have reorder (q:κ→ι→ι→ℝ) :
      (∑ i,∑ j,∑ r,q r i j)=∑ r,∑ i,∑ j,q r i j := by
    calc
      _=∑ i,∑ r,∑ j,q r i j := by
        apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]
      _=_ := Finset.sum_comm
  have split (r:κ) : ∑ i,∑ j,f r i j=
      (∑ i,(a r i:ℝ)*(x i).re)^2+(∑ i,(a r i:ℝ)*(x i).im)^2 := by
    simp only [pow_two,Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    simp [f,Complex.mul_re]; ring
  simp only [uGram,Rat.cast_sum,Rat.cast_mul,Finset.sum_mul]
  change 0 ≤ ∑ i,∑ j,∑ r,f r i j
  rw [reorder]; apply Finset.sum_nonneg
  intro r _; rw [split]; positivity

/-- For any list of word pairs and any integer factor rows, the Gram-weighted form scattered
through `cutTerms` is nonnegative at every field of letter values. -/
theorem cut_nonneg_cols (L:ℕ→ℂ) (cols:List Pair) (D:ℕ) (u:Rows) :
    0 ≤ ∑ i:Fin cols.length,∑ j:Fin cols.length,(gramAt D u i.val j.val:ℝ)*
      (interpret L (cutTerms (cols.get i) (cols.get j))).re := by
  simp only [gramAt_sum,cut_value]
  exact kernel_square _ _

/-! ### Physical forms and their zero means -/

def physicalForm4 (M : Matrix N4 N4 ℚ) (T : ℝ) (z : ℂ) := ∑ i,∑ j,(M i j:ℝ)*
  (((word (indexedWord4 i)).eval (psi:ℝ) T z)*star ((word (indexedWord4 j)).eval (psi:ℝ) T z)).re
def simpleGate (z:ℂ) : ℝ := if Zeta23.zeroMult z=1 then 1 else 0

theorem physicalForm4_eq (M : Matrix N4 N4 ℚ) (T:ℝ) (z:ℂ) :
    physicalForm4 M T z=evalMatrix4 M (field psi T z) := by
  simp [physicalForm4,evalMatrix4,sample,word_value]

theorem matrix_limit4 (rh:RiemannHypothesis) (w:TMA.HeightWeight) (M:Matrix N4 N4 ℚ) :
    ∃ a:ℝ,MomentLimit w (physicalForm4 M) a := by
  let W:=fun i:N4=>word (indexedWord4 i)
  let c:=fun i j:N4=>pairing ((W i).kern.dilate (psi:ℝ)) ((W j).kern.dilate (psi:ℝ))
  refine ⟨∑ i,∑ j,(M i j:ℝ)*c i j,?_⟩
  apply MomentLimit.sum Finset.univ
  intro i _
  apply MomentLimit.sum Finset.univ
  intro j _
  obtain ⟨hi,li⟩:=admissible_valid (listed_valid4 (indexedWord4_mem i))
  obtain ⟨hj,lj⟩:=admissible_valid (listed_valid4 (indexedWord4_mem j))
  exact ((inputs_of_RH rh).word_mean w (by norm_num [psi]) (by norm_num [psi])
    (W i) (W j) hi hj li lj).const_mul (M i j:ℝ)

def flagged4 (rep:Bool) (x:Bank4) (T:ℝ) (z:ℂ) :=
  flag rep (Zeta23.zeroMult z)*evalBank4 x (field psi T z)

theorem zero_nonneg4 (w:TMA.HeightWeight) (rep:Bool) : MomentNonneg w (flagged4 rep emptyBank4) := by
  intro ε hε
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T ht
  exact ⟨0,by simpa [flagged4,eval_empty4] using (hasSum_zero (β:=Zeta23.zetaZeroConfig.carrier) (α:=ℝ)),
    neg_nonpos.mpr (mul_nonneg hε.le (dsc_nonneg_of_one_le ht))⟩

theorem add_nonneg4 {w : TMA.HeightWeight} {f g : ℝ→ℂ→ℝ} (h : MomentNonneg w f) (k : MomentNonneg w g) :
    MomentNonneg w (fun T z=>f T z+g T z) := by
  intro ε hε
  filter_upwards [h (ε/2) (half_pos hε),k (ε/2) (half_pos hε)] with T ⟨u,hu,bu⟩ ⟨v,hv,bv⟩
  refine ⟨u+v,?_,?_⟩
  · simpa only [mul_add] using hu.add hv
  · linarith

/-! ### Accepting one block -/

/-- A vanishing-box block over any column family whose emitted pairs land among the 580 words. -/
theorem accept_cols4 (rh:RiemannHypothesis) (w:TMA.HeightWeight) (rep:Bool) (x:Bank4)
    (hx:MomentNonneg w (flagged4 rep x)) (cols:List Pair)
    (hc:∀ a∈cols,∀ b∈cols,∀ t∈cutTerms a b,permitted4 t.2) (D:ℕ) (u:Rows) :
    MomentNonneg w (flagged4 rep (expandG4 cols (gramAt D u) cutTerms x)) := by
  let Dk:=expandG4 cols (gramAt D u) cutTerms emptyBank4
  let inc:=fun x:Bank4=>expandG4 cols (gramAt D u) cutTerms x
  have expand_eq (L:ℕ→ℂ) (y:Bank4): evalBank4 (inc y) L=evalBank4 y L+
      ∑ i:Fin cols.length,∑ j:Fin cols.length,(gramAt D u i.val j.val:ℝ)*
      (interpret L (cutTerms (cols.get i) (cols.get j))).re :=
    expandG4_value _ _ _ hc _ _
  have nn (L:ℕ→ℂ) : 0 ≤ evalBank4 Dk L := by
    rw [show Dk=inc emptyBank4 from rfl,expand_eq,eval_empty4,zero_add]; exact cut_nonneg_cols L cols D u
  have hsum (L:ℕ→ℂ) : evalBank4 (inc x) L=evalBank4 x L+evalBank4 Dk L := by
    rw [show Dk=inc emptyBank4 from rfl,expand_eq,expand_eq,eval_empty4,zero_add]
  obtain ⟨c,hlim⟩:=matrix_limit4 rh w (atCell4 Dk)
  have md : MomentNonneg w (flagged4 rep Dk) := by
    intro ε hε
    filter_upwards [hlim 1 one_pos,eventually_ge_atTop (1:ℝ)] with T ⟨v,hv,_⟩ ht
    have hb (z:ℂ) : 0 ≤ flag rep (Zeta23.zeroMult z) ∧ flag rep (Zeta23.zeroMult z) ≤ 1 := by
      unfold flag; split_ifs <;> norm_num
    have hpos (z:Zeta23.zetaZeroConfig.carrier) : 0 ≤ TMA.cw w.h T z*flagged4 rep Dk T z :=
      mul_nonneg (TMA.cw_nonneg w T z) (mul_nonneg (hb z).1 (nn _))
    have hsu : Summable (fun z:Zeta23.zetaZeroConfig.carrier=>TMA.cw w.h T z*flagged4 rep Dk T z) := by
      apply Summable.of_nonneg_of_le hpos _ hv.summable
      intro z
      rw [physicalForm4_eq (M:=(atCell4 Dk:Matrix N4 N4 ℚ)) T (z:ℂ)]
      apply mul_le_mul_of_nonneg_left _ (TMA.cw_nonneg w T z)
      exact mul_le_of_le_one_left (nn _) (hb z).2
    exact ⟨_,hsu.hasSum,(neg_nonpos.mpr (mul_nonneg hε.le (dsc_nonneg_of_one_le ht))).trans (tsum_nonneg hpos)⟩
  convert add_nonneg4 hx md using 1
  funext T z; change _*evalBank4 (inc x) _=_; rw [hsum,mul_add]; rfl

/-- A VB4 block. -/
theorem accept_cut4 (rh:RiemannHypothesis) (w:TMA.HeightWeight) (rep:Bool) (x:Bank4)
    (hx:MomentNonneg w (flagged4 rep x)) (s:ℕ) (hs:s ≤ 10) (D:ℕ) (u:Rows) :
    MomentNonneg w (flagged4 rep (expandG4 (cut4Columns s) (gramAt D u) cutTerms x)) :=
  accept_cols4 rh w rep x hx _ (fun _ ha _ hb _ ht=>cut4_permitted hs ha hb ht) D u

/-- An FHLF2 block (`B = some k`) or the LF3 block (`B = none`). -/
theorem accept_lf4 (rh:RiemannHypothesis) (w:TMA.HeightWeight) (rep:Bool) (x:Bank4)
    (hx:MomentNonneg w (flagged4 rep x)) (B:Option ℕ) (hb:B.getD 10 ≤ 10) (D:ℕ) (u:Rows) :
    MomentNonneg w (flagged4 rep (expandG4 (lfColumns4 B) (gramAt D u) (lfTerms (mu rep)) x)) := by
  let cs:=lfColumns4 B
  let c:=cs.get
  have hm (i:Fin cs.length):c i∈lfColumns4 B:=List.get_mem ..
  have h:=localized rh w rep c (fun i=>(column_bound4 (hm i)).1)
    (fun i=>(column_bound4 (hm i)).2.1) (fun (r:Fin u.size) (i:Fin cs.length)=>rowCoeff D u r i.val)
  convert add_nonneg4 hx h using 1
  funext T z
  simp only [flagged4,expandG4_value (lfColumns4 B) (gramAt D u) (lfTerms (mu rep))
    (fun _ hi _ hj _ ht=>lf4_permitted hb hi hj _ ht),mul_add,gramAt_sum]
  rfl

/-! ### Accepting a list of blocks -/

theorem selected_bank4 (rh:RiemannHypothesis) (w:TMA.HeightWeight) (rep:Bool) (D:ℕ) (bs:List Block4)
    (hb:∀ b∈bs,admissibleBlock4 b=true) : MomentNonneg w (flagged4 rep (assemble4 D (mu rep) bs)) := by
  have go (cs:List Block4) (x:Bank4) (hx:MomentNonneg w (flagged4 rep x))
      (hc:∀ b∈cs,admissibleBlock4 b=true) :
      MomentNonneg w (flagged4 rep (cs.foldl (scatter4 D (mu rep)) x)) := by
    induction cs generalizing x with
    | nil => exact hx
    | cons b bs ih =>
      apply ih _ _ (fun d h=>hc d (List.mem_cons_of_mem _ h))
      have a:=hc b (by simp)
      obtain ⟨sh,u⟩:=b
      cases sh with
      | cut4 s => exact accept_cut4 rh w rep x hx _ (of_decide_eq_true a) D _
      | lf4 B => exact accept_lf4 rh w rep x hx _ (of_decide_eq_true a) D _
  exact go bs emptyBank4 (zero_nonneg4 w rep) hb

/-- The simple-zero mean of the symmetrized Y matrix of any admissible block list is nonnegative. -/
theorem selectedY4 (rh:RiemannHypothesis) (w:TMA.HeightWeight) (D:ℕ) (ys:List Block4)
    (hb:∀ b∈ys,admissibleBlock4 b=true) :
    MomentNonneg w (fun T z=>simpleGate z*physicalForm4 (symmBank4 (assemble4 D 1 ys)) T z) := by
  have h:=selected_bank4 rh w false D ys hb
  intro ε hε
  filter_upwards [h ε hε] with T ⟨v,hv,hv'⟩
  refine ⟨v,hv.congr_fun (fun z=>?_),hv'⟩
  rw [physicalForm4_eq,eval_symm4]; rfl

/-- The repeated-zero mean of the symmetrized Z matrix of any admissible block list is
nonnegative. -/
theorem selectedZ4 (rh:RiemannHypothesis) (w:TMA.HeightWeight) (D:ℕ) (zs:List Block4)
    (hb:∀ b∈zs,admissibleBlock4 b=true) :
    MomentNonneg w (fun T z=>(1-simpleGate z)*physicalForm4 (symmBank4 (assemble4 D 2 zs)) T z) := by
  have h:=selected_bank4 rh w true D zs hb
  intro ε hε
  filter_upwards [h ε hε] with T ⟨v,hv,hv'⟩
  refine ⟨v,hv.congr_fun (fun z=>?_),hv'⟩
  rw [physicalForm4_eq,eval_symm4]
  have hh:=Zeta23.zetaSeam.one_le_mult z z.2
  change _*((1-simpleGate _)*_)=_*((flag true (Zeta23.zeroMult z))*_)
  have eq : 1-simpleGate (z:ℂ)=flag true (Zeta23.zeroMult z) := by
    simp only [simpleGate,flag,ite_true]
    by_cases hh1:Zeta23.zeroMult z=1
    · simp [hh1]
    · have hh2 : 2 ≤ Zeta23.zeroMult z := by omega
      simp [hh1,hh2]
  rw [eq]; rfl

#print axioms cut_nonneg_cols
#print axioms selected_bank4
#print axioms selectedY4
#print axioms selectedZ4
end Frontier580
end
