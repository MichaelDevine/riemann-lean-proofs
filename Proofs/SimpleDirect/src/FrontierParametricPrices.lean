/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Polymorphic bookkeeping and general factored cubature normalization. -/
import FrontierAtomLinear
noncomputable section
namespace FrontierCubature
open FortyBoxMarked FrontierMixedTable
open scoped BigOperators

def sharedOf (T:List WP→ℕ→ℚ) (w:List ℕ) (j:ℕ) (ms:List ℕ) : ℚ :=
  let v:=w.map fun c=>(c,0)
  match ms with
  | []=>T v j
  | [a]=>((List.range w.length).map fun i=>T (bumpAt v i (a+1)) j).sum
  | [a,b]=>((List.range w.length).map fun i=>((List.range w.length).map fun k=>
    if i=k then 0 else T (bumpAt (bumpAt v i (a+1)) k (b+1)) j).sum).sum
  | _=>0
def momentOf (C:ℕ→ℕ→ℚ) (w:List ℕ) (a:List (ℕ×ℕ)) : ℚ :=
  (w.zipIdx.map fun z=>C z.1 ((a.filter (fun x=>x.1=z.2)).map Prod.snd).sum).prod
def partOf (T:List WP→ℕ→ℚ) (C:ℕ→ℕ→ℚ) (ψ θ:ℚ) (β rad:ℕ→ℕ→ℚ) (marks:List ℕ) (j:ℕ) (w r:List ℕ) : ℚ :=
  let ids:=List.range r.length
  let unit:=momentOf C r []
  let lin:=(ids.map fun i=>momentOf C r [(i,1)]).sum
  let sq:=(ids.map fun i=>momentOf C r [(i,2)]).sum
  let cross:=(ids.map fun i=>(ids.map fun k=>if i<k then momentOf C r [(i,1),(k,1)] else 0).sum).sum
  let f:=unit/2-ψ*lin+ψ^2*(cross-sq/2)
  let h:=unit-ψ*lin
  let base (m:List ℕ):=f*sharedOf T w j m+h*θ/(j+1:ℚ)*sharedOf T w (j+1) m
  let single (a:ℕ) (m:List ℕ):=h*rad (a+1) j*sharedOf T w (a+j+2) m-
    unit*(a:ℚ)/(2*((a:ℚ)+2))*rad (a+2) j*sharedOf T w (a+j+3) m
  match marks with
  | []=>base []
  | [a]=>ψ^(a+1)*base [a]+single a []
  | [a,b]=>ψ^(a+b+2)*base [a,b]+ψ^(a+1)*single b [a]+ψ^(b+1)*single a [b]+
    unit*β (a+1) (b+1)*rad (a+b+3) j*sharedOf T w (a+b+j+4) []
  | _=>0
theorem part_as (ms:List ℕ) (j:ℕ) (L R:List ℕ):
    part ms j L R=partOf FrontierMixedTable.trunc cm FrontierWords.psi θ beta radial ms j L R:=by
  cases ms with
  | nil=>rfl
  | cons a ms=>cases ms with
    | nil=>rfl
    | cons b ms=>cases ms <;> rfl

def otherOf (C:ℕ→ℕ→ℚ) : (d:ℕ)→(Fin d→ℕ)→(Fin d→ℕ)→(Fin d→Bool)→ℚ
 | 0,_,_,_=>1
 | d+1,c,p,s=>(if s 0 then 1 else C (c 0) (p 0))*otherOf C d (fun i=>c i.succ) (fun i=>p i.succ) (fun i=>s i.succ)
theorem spec_other {d:ℕ} (c p:Fin d→ℕ) (s:Fin d→Bool): otherOf cm d c p s=spectators d c p s:=by
  induction d with
  | zero=>rfl
  | succ d h=>simp only [otherOf,spectators,h]

def priceOf {d:ℕ} (T:List WP→ℕ→ℚ) (C:ℕ→ℕ→ℚ) (ts:List (Term d)) (c:Fin d→ℕ) (s:Fin d→Bool):=
    (ts.map fun v=>v.coef*(otherOf C d c v.powers s*T (selected d c v.powers s) (v.degree+1))).sum
theorem spec_price {d:ℕ} (ts:List (Term d)) (c:Fin d→ℕ) (s:Fin d→Bool):
    priceOf FrontierMixedTable.trunc cm ts c s=termPrices ts c s:=by simp [priceOf,termPrices,Term.int,spec_other]

/-! ### General Parametric Factored Cubature Engine -/

def actWords : (d : ℕ) → (Fin d → ℕ) → (Fin d → Bool) → List ℕ
  | 0, _, _ => []
  | d + 1, c, s =>
    let q := actWords d (fun i => c i.succ) (fun i => s i.succ)
    if s 0 then c 0 :: q else q

def specWords : (d : ℕ) → (Fin d → ℕ) → (Fin d → Bool) → List ℕ
  | 0, _, _ => []
  | d + 1, c, s =>
    let q := specWords d (fun i => c i.succ) (fun i => s i.succ)
    if s 0 then q else c 0 :: q

def toVec : {d : ℕ} → (Fin d → ℕ) → (Fin d → ℕ)
  | 0, _ => ![]
  | _ + 1, f => Matrix.vecCons (f 0) (toVec (fun i => f i.succ))

def finList : (d : ℕ) → List (Fin d)
  | 0 => []
  | d + 1 => 0 :: (finList d).map Fin.succ

def mux {d : ℕ} (s : Fin d → Bool) (pa ps : Fin d → ℕ) : Fin d → ℕ :=
  fun i => if s i then pa i else ps i

def pZero {d : ℕ} : Fin d → ℕ := fun _ => 0
def pOne {d : ℕ} (i : Fin d) (v : ℕ) : Fin d → ℕ := fun m => if m = i then v else 0
def pTwo {d : ℕ} (i : Fin d) (u : ℕ) (k : Fin d) (v : ℕ) : Fin d → ℕ :=
  fun m => if m = i then u else if m = k then v else 0

def valOpt : Option ℚ → ℚ
  | none => 1
  | some x => x

def mulOpt : Option ℚ → Option ℚ → ℚ
  | none, none => 1
  | none, some y => y
  | some x, none => x
  | some x, some y => x * y

def mulOptOpt : Option ℚ → Option ℚ → Option ℚ
  | none, y => y
  | x, none => x
  | some x, some y => some (x * y)

def actList {d : ℕ} (s : Fin d → Bool) (ψ : ℚ) (ms : List ℕ) (extra : Option ℚ) :
    List (Option ℚ × (Fin d → ℕ)) :=
  let act := (finList d).filter s
  match ms with
  | [] => [(extra, pZero)]
  | [a] =>
    let c := mulOptOpt (some (ψ ^ (a + 1))) extra
    act.map fun i => (c, pOne i (a + 1))
  | [a, b] =>
    let c := mulOptOpt (some (ψ ^ (a + b + 2))) extra
    act.flatMap fun i =>
      (act.filter (fun k => decide (i ≠ k))).map fun k => (c, pTwo i (a + 1) k (b + 1))
  | _ => []

def specUnit {d : ℕ} : List (Option ℚ × (Fin d → ℕ)) := [(none, pZero)]

def specH {d : ℕ} (s : Fin d → Bool) (ψ : ℚ) : List (Option ℚ × (Fin d → ℕ)) :=
  let sp := (finList d).filter (fun i => !s i)
  (none, pZero) :: sp.map fun j => (some (-ψ), pOne j 1)

def specF {d : ℕ} (s : Fin d → Bool) (ψ : ℚ) : List (Option ℚ × (Fin d → ℕ)) :=
  let sp := (finList d).filter (fun i => !s i)
  [(some (1 / 2), pZero)] ++
    (sp.map fun j => (some (-ψ), pOne j 1)) ++
    (sp.map fun j => (some (-(ψ ^ 2 / 2)), pOne j 2)) ++
    (sp.flatMap fun j => (sp.filter (fun k => decide (j < k))).map fun k => (some (ψ ^ 2), pTwo j 1 k 1))

def combine {d : ℕ} (s : Fin d → Bool) (A B : List (Option ℚ × (Fin d → ℕ))) (deg : ℕ) : List (Term d) :=
  A.flatMap fun a => B.map fun b => ⟨mulOpt a.1 b.1, deg, toVec (mux s a.2 b.2)⟩

def baseTerms {d : ℕ} (s : Fin d → Bool) (ψ θ : ℚ) (m : List ℕ) (n : ℕ) : List (Term d) :=
  let th := some (θ / ((n + 1 : ℕ) + 1 : ℚ))
  combine s (actList s ψ m none) (specF s ψ) n ++
  combine s (actList s ψ m th) (specH s ψ) (n + 1)

def singleTerms {d : ℕ} (s : Fin d → Bool) (ψ : ℚ) (rad : ℕ → ℕ → ℚ) (x : ℕ) (m : List ℕ) (n : ℕ) : List (Term d) :=
  let r1 := some (rad (x + 1) (n + 1))
  let r2 := some (-((x : ℚ) / (2 * ((x : ℚ) + 2))) * rad (x + 2) (n + 1))
  combine s (actList s ψ m r1) (specH s ψ) (n + x + 2) ++
  combine s (actList s ψ m r2) specUnit (n + x + 3)

def genTerms {d : ℕ} (s : Fin d → Bool) (ψ θ : ℚ) (β rad : ℕ → ℕ → ℚ) (ms : List ℕ) (n : ℕ) : List (Term d) :=
  match ms with
  | [] => baseTerms s ψ θ [] n
  | [a] => baseTerms s ψ θ [a] n ++ singleTerms s ψ rad a [] n
  | [a, b] =>
    baseTerms s ψ θ [a, b] n ++ singleTerms s ψ rad b [a] n ++ singleTerms s ψ rad a [b] n ++
    combine s (actList s ψ [] (some (β (a + 1) (b + 1) * rad (a + b + 3) (n + 1)))) specUnit (n + a + b + 4)
  | _ => []

/-! ### Structural Helpers (Zero-Linarith / Zero-Repeated-Omega) -/

private theorem toVec_apply {d : ℕ} (f : Fin d → ℕ) (i : Fin d) : toVec f i = f i := by
  induction d with
  | zero => exact i.elim0
  | succ d ih =>
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j; exact ih (fun k => f k.succ) j

private theorem mulOpt_eq (x y : Option ℚ) : mulOpt x y = valOpt x * valOpt y := by
  cases x <;> cases y <;> simp [mulOpt, valOpt]

private theorem mulOptOpt_eq (x y : Option ℚ) : valOpt (mulOptOpt x y) = valOpt x * valOpt y := by
  cases x <;> cases y <;> simp [mulOptOpt, valOpt]

private theorem selected_ext {d : ℕ} (c p q : Fin d → ℕ) (s : Fin d → Bool)
    (h : ∀ i, s i = true → p i = q i) : selected d c p s = selected d c q s := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [selected]
    rw [ih (fun i => c i.succ) (fun i => p i.succ) (fun i => q i.succ) (fun i => s i.succ)
      (fun i hi => h i.succ hi)]
    cases hs : s 0
    · rfl
    · rw [h 0 hs]

private theorem otherOf_ext {d : ℕ} (C : ℕ → ℕ → ℚ) (c p q : Fin d → ℕ) (s : Fin d → Bool)
    (h : ∀ i, s i = false → p i = q i) : otherOf C d c p s = otherOf C d c q s := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [otherOf]
    rw [ih (fun i => c i.succ) (fun i => p i.succ) (fun i => q i.succ) (fun i => s i.succ)
      (fun i hi => h i.succ hi)]
    cases hs : s 0
    · simp only [Bool.false_eq_true, ite_false, h 0 hs]
    · rfl

private theorem selected_toVec_mux {d : ℕ} (c pa ps : Fin d → ℕ) (s : Fin d → Bool) :
    selected d c (toVec (mux s pa ps)) s = selected d c pa s :=
  selected_ext c _ pa s fun i hi => by rw [toVec_apply, mux, hi]; simp

private theorem otherOf_toVec_mux {d : ℕ} (C : ℕ → ℕ → ℚ) (c pa ps : Fin d → ℕ) (s : Fin d → Bool) :
    otherOf C d c (toVec (mux s pa ps)) s = otherOf C d c ps s :=
  otherOf_ext C c _ ps s fun i hi => by rw [toVec_apply, mux, hi]; simp

private def evalActQ {d : ℕ} (T : List WP → ℕ → ℚ) (c : Fin d → ℕ) (s : Fin d → Bool) (deg : ℕ)
    (A : List (Option ℚ × (Fin d → ℕ))) : ℚ :=
  (A.map fun a => valOpt a.1 * T (selected d c a.2 s) (deg + 1)).sum

private def evalSpecQ {d : ℕ} (C : ℕ → ℕ → ℚ) (c : Fin d → ℕ) (s : Fin d → Bool)
    (B : List (Option ℚ × (Fin d → ℕ))) : ℚ :=
  (B.map fun b => valOpt b.1 * otherOf C d c b.2 s).sum

private def monAct {d : ℕ} (s : Fin d → Bool) (p : Fin d → ℕ) (t : Fin d → ℝ) : ℝ :=
  ∏ i, if s i then t i ^ p i else 1

private def monSpec {d : ℕ} (s : Fin d → Bool) (p : Fin d → ℕ) (t : Fin d → ℝ) : ℝ :=
  ∏ i, if s i then 1 else t i ^ p i

private def evalActR {d : ℕ} (s : Fin d → Bool) (t : Fin d → ℝ)
    (A : List (Option ℚ × (Fin d → ℕ))) : ℝ :=
  (A.map fun a => (valOpt a.1 : ℝ) * monAct s a.2 t).sum

private def evalSpecR {d : ℕ} (s : Fin d → Bool) (t : Fin d → ℝ)
    (B : List (Option ℚ × (Fin d → ℕ))) : ℝ :=
  (B.map fun b => (valOpt b.1 : ℝ) * monSpec s b.2 t).sum

private theorem mon_toVec_mux {d : ℕ} (s : Fin d → Bool) (pa ps : Fin d → ℕ) (t : Fin d → ℝ) :
    mon (toVec (mux s pa ps)) t = monAct s pa t * monSpec s ps t := by
  unfold mon monAct monSpec
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [toVec_apply, mux]
  cases s i <;> simp

private theorem sum_const_mul_list {α R : Type*} [Semiring R] (L : List α) (c : R) (f : α → R) :
    (L.map fun x => c * f x).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, mul_add]; rw [ih]

private theorem sum_mul_const_list {α R : Type*} [Semiring R] (L : List α) (c : R) (f : α → R) :
    (L.map fun x => f x * c).sum = (L.map f).sum * c := by
  induction L with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, add_mul]; rw [ih]

private theorem sum_flatMap_eq {α R : Type*} [AddCommMonoid R] (L : List α) (f : α → List R) :
    (L.flatMap f).sum = (L.map fun x => (f x).sum).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

private theorem sum_flatMap_mul {α β R : Type*} [CommSemiring R] (A : List α) (B : List β)
    (f : α → R) (g : β → R) :
    (A.flatMap fun a => B.map fun b => f a * g b).sum = (A.map f).sum * (B.map g).sum := by
  rw [sum_flatMap_eq]
  have h : (A.map fun a => (B.map fun b => f a * g b).sum) = A.map fun a => f a * (B.map g).sum :=
    List.map_congr_left fun a _ => sum_const_mul_list B (f a) g
  rw [h, sum_mul_const_list]

private theorem priceOf_append {d : ℕ} (T : List WP → ℕ → ℚ) (C : ℕ → ℕ → ℚ)
    (xs ys : List (Term d)) (c : Fin d → ℕ) (s : Fin d → Bool) :
    priceOf T C (xs ++ ys) c s = priceOf T C xs c s + priceOf T C ys c s := by
  simp only [priceOf, List.map_append, List.sum_append]

private theorem termValues_append {d : ℕ} (xs ys : List (Term d)) (s : Fin d → Bool) (t : Fin d → ℝ) :
    termValues (xs ++ ys) s t = termValues xs s t + termValues ys s t := by
  simp only [termValues, List.map_append, List.sum_append]

private theorem priceOf_combine {d : ℕ} (T : List WP → ℕ → ℚ) (C : ℕ → ℕ → ℚ)
    (s : Fin d → Bool) (A B : List (Option ℚ × (Fin d → ℕ))) (deg : ℕ) (c : Fin d → ℕ) :
    priceOf T C (combine s A B deg) c s = evalActQ T c s deg A * evalSpecQ C c s B := by
  unfold priceOf combine evalActQ evalSpecQ
  rw [List.map_flatMap]
  have h1 : (fun a : Option ℚ × (Fin d → ℕ) =>
      List.map (fun v : Term d => v.coef * (otherOf C d c v.powers s * T (selected d c v.powers s) (v.degree + 1)))
        (List.map (fun b : Option ℚ × (Fin d → ℕ) => (⟨mulOpt a.1 b.1, deg, toVec (mux s a.2 b.2)⟩ : Term d)) B)) =
      (fun a => B.map fun b => (valOpt a.1 * T (selected d c a.2 s) (deg + 1)) * (valOpt b.1 * otherOf C d c b.2 s)) := by
    funext a; rw [List.map_map]; refine List.map_congr_left fun b _ => ?_
    change mulOpt a.1 b.1 * (otherOf C d c (toVec (mux s a.2 b.2)) s * T (selected d c (toVec (mux s a.2 b.2)) s) (deg + 1)) = _
    rw [mulOpt_eq, selected_toVec_mux, otherOf_toVec_mux]
    ring
  rw [h1, sum_flatMap_mul]

private theorem termValues_combine {d : ℕ} (s : Fin d → Bool) (A B : List (Option ℚ × (Fin d → ℕ)))
    (deg : ℕ) (t : Fin d → ℝ) :
    termValues (combine s A B deg) s t = evalActR s t A * evalSpecR s t B * cap s (deg + 1) t := by
  unfold termValues combine evalActR evalSpecR
  rw [List.map_flatMap]
  have h1 : (fun a : Option ℚ × (Fin d → ℕ) =>
      List.map (fun v : Term d => v.val s t)
        (List.map (fun b : Option ℚ × (Fin d → ℕ) => (⟨mulOpt a.1 b.1, deg, toVec (mux s a.2 b.2)⟩ : Term d)) B)) =
      (fun a => B.map fun b => ((valOpt a.1 : ℝ) * monAct s a.2 t) * (((valOpt b.1 : ℝ) * monSpec s b.2 t) * cap s (deg + 1) t)) := by
    funext a; rw [List.map_map]; refine List.map_congr_left fun b _ => ?_
    change ((mulOpt a.1 b.1 : ℚ) : ℝ) * (mon (toVec (mux s a.2 b.2)) t * cap s (deg + 1) t) = _
    rw [mulOpt_eq, Rat.cast_mul, mon_toVec_mux]
    ring
  rw [h1, sum_flatMap_mul, sum_mul_const_list, mul_assoc]

/-! ### Real One-Factor Evaluations -/

private theorem sum_filter_finList {d : ℕ} (p : Fin d → Bool) (f : Fin d → ℝ) :
    (((finList d).filter p).map f).sum = ∑ i : Fin d, if p i then f i else 0 := by
  induction d with
  | zero => simp [finList]
  | succ d ih =>
    rw [finList, List.filter_cons, Fin.sum_univ_succ]
    cases hp : p 0
    · simp only [Bool.false_eq_true, ite_false, zero_add, List.filter_map, List.map_map]
      exact ih (fun i => p i.succ) (fun i => f i.succ)
    · simp only [ite_true, List.map_cons, List.sum_cons, List.filter_map, List.map_map]
      congr 1
      exact ih (fun i => p i.succ) (fun i => f i.succ)

private theorem monAct_zero {d : ℕ} (s : Fin d → Bool) (t : Fin d → ℝ) :
    monAct s pZero t = 1 := by
  unfold monAct pZero
  refine Finset.prod_eq_one fun i _ => ?_
  cases s i <;> simp

private theorem monAct_one {d : ℕ} {s : Fin d → Bool} {i : Fin d} (hi : s i = true) (v : ℕ) (t : Fin d → ℝ) :
    monAct s (pOne i v) t = t i ^ v := by
  unfold monAct pOne
  rw [Finset.prod_eq_single i]
  · simp [hi]
  · intro j _ hj; cases s j <;> simp [hj]
  · intro h; exact absurd (Finset.mem_univ i) h

private theorem monAct_two {d : ℕ} {s : Fin d → Bool} {i k : Fin d}
    (hi : s i = true) (hk : s k = true) (hik : i ≠ k) (u v : ℕ) (t : Fin d → ℝ) :
    monAct s (pTwo i u k v) t = t i ^ u * t k ^ v := by
  rw [← monAct_one hi u t, ← monAct_one hk v t]
  unfold monAct pTwo pOne
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun m _ => ?_
  by_cases hmi : m = i
  · subst hmi; simp [hi, hik]
  · by_cases hmk : m = k
    · subst hmk; simp [hk, hmi]
    · cases s m <;> simp [hmi, hmk]

private theorem monSpec_zero {d : ℕ} (s : Fin d → Bool) (t : Fin d → ℝ) :
    monSpec s pZero t = 1 := by
  unfold monSpec pZero
  refine Finset.prod_eq_one fun i _ => ?_
  cases s i <;> simp

private theorem monSpec_one {d : ℕ} {s : Fin d → Bool} {j : Fin d} (hj : s j = false) (v : ℕ) (t : Fin d → ℝ) :
    monSpec s (pOne j v) t = t j ^ v := by
  unfold monSpec pOne
  rw [Finset.prod_eq_single j]
  · simp [hj]
  · intro m _ hm; cases s m <;> simp [hm]
  · intro h; exact absurd (Finset.mem_univ j) h

private theorem monSpec_two {d : ℕ} {s : Fin d → Bool} {j k : Fin d}
    (hj : s j = false) (hk : s k = false) (hjk : j ≠ k) (u v : ℕ) (t : Fin d → ℝ) :
    monSpec s (pTwo j u k v) t = t j ^ u * t k ^ v := by
  rw [← monSpec_one hj u t, ← monSpec_one hk v t]
  unfold monSpec pTwo pOne
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun m _ => ?_
  by_cases hmj : m = j
  · subst hmj; simp [hj, hjk]
  · by_cases hmk : m = k
    · subst hmk; simp [hk, hmj]
    · cases s m <;> simp [hmj, hmk]

private theorem evalActR_0 {d : ℕ} (s : Fin d → Bool) (ψ : ℚ) (extra : Option ℚ) (t : Fin d → ℝ) :
    evalActR s t (actList s ψ [] extra) = (valOpt extra : ℝ) := by
  simp [evalActR, actList, monAct_zero]

private theorem evalActR_1 {d : ℕ} (s : Fin d → Bool) (ψ : ℚ) (a : ℕ) (extra : Option ℚ) (t : Fin d → ℝ) :
    evalActR s t (actList s ψ [a] extra) =
      (valOpt extra : ℝ) * ((ψ : ℝ) ^ (a + 1) * markSum s t (a + 1)) := by
  unfold evalActR actList
  rw [List.map_map]
  have h1 : List.map ((fun x : Option ℚ × (Fin d → ℕ) => (valOpt x.1 : ℝ) * monAct s x.2 t) ∘
      fun i => (mulOptOpt (some (ψ ^ (a + 1))) extra, pOne i (a + 1))) ((finList d).filter s) =
      List.map (fun i => ((valOpt (mulOptOpt (some (ψ ^ (a + 1))) extra) : ℝ)) * t i ^ (a + 1)) ((finList d).filter s) := by
    refine List.map_congr_left fun i hi => ?_
    have hs : s i = true := (List.mem_filter.mp hi).2
    simp only [Function.comp_apply, monAct_one hs]
  rw [h1, sum_const_mul_list, sum_filter_finList, mulOptOpt_eq, valOpt, Rat.cast_mul, Rat.cast_pow]
  unfold markSum
  ring

private theorem add_two_split (a b : ℕ) : a + b + 2 = (a + 1) + (b + 1) := by ac_rfl

private theorem evalActR_2 {d : ℕ} (s : Fin d → Bool) (ψ : ℚ) (a b : ℕ) (extra : Option ℚ) (t : Fin d → ℝ) :
    evalActR s t (actList s ψ [a, b] extra) =
      (valOpt extra : ℝ) * (((ψ : ℝ) ^ (a + 1) * markSum s t (a + 1)) * ((ψ : ℝ) ^ (b + 1) * markSum s t (b + 1)) -
        (ψ : ℝ) ^ ((a + 1) + (b + 1)) * markSum s t ((a + 1) + (b + 1))) := by
  unfold evalActR actList
  set act := (finList d).filter s
  let C : ℝ := (valOpt (mulOptOpt (some (ψ ^ (a + b + 2))) extra) : ℝ)
  rw [List.map_flatMap, sum_flatMap_eq]
  have hinner (i : Fin d) (hi : i ∈ act) :
      (List.map (fun x : Option ℚ × (Fin d → ℕ) => (valOpt x.1 : ℝ) * monAct s x.2 t)
        (List.map (fun k => (mulOptOpt (some (ψ ^ (a + b + 2))) extra, pTwo i (a + 1) k (b + 1)))
          (act.filter (fun k => decide (i ≠ k))))).sum =
      C * (t i ^ (a + 1) * markSum s t (b + 1) - t i ^ ((a + 1) + (b + 1))) := by
    have hsi : s i = true := (List.mem_filter.mp hi).2
    rw [List.map_map]
    have hm : List.map ((fun x : Option ℚ × (Fin d → ℕ) => (valOpt x.1 : ℝ) * monAct s x.2 t) ∘
        fun k => (mulOptOpt (some (ψ ^ (a + b + 2))) extra, pTwo i (a + 1) k (b + 1)))
          (act.filter (fun k => decide (i ≠ k))) =
        List.map (fun k => C * (t i ^ (a + 1) * t k ^ (b + 1))) (act.filter (fun k => decide (i ≠ k))) := by
      refine List.map_congr_left fun k hk => ?_
      have hk1 := List.mem_filter.mp hk
      have hsk : s k = true := (List.mem_filter.mp hk1.1).2
      have hik : i ≠ k := of_decide_eq_true hk1.2
      change C * monAct s (pTwo i (a + 1) k (b + 1)) t = C * (t i ^ (a + 1) * t k ^ (b + 1))
      rw [monAct_two hsi hsk hik]
    rw [hm, sum_const_mul_list]
    congr 1
    have hfilt : act.filter (fun k => decide (i ≠ k)) = (finList d).filter (fun k => decide (i ≠ k) && s k) := by
      unfold act; rw [List.filter_filter]
    rw [hfilt, sum_filter_finList]
    have hsingle : t i ^ ((a + 1) + (b + 1)) =
        ∑ k : Fin d, if k = i then t i ^ ((a + 1) + (b + 1)) else 0 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hsplit : (∑ k : Fin d, if (decide (i ≠ k) && s k) = true then t i ^ (a + 1) * t k ^ (b + 1) else 0) +
        t i ^ ((a + 1) + (b + 1)) = t i ^ (a + 1) * markSum s t (b + 1) := by
      rw [hsingle, ← Finset.sum_add_distrib]
      unfold markSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hik : i = k
      · subst hik; simp [hsi, pow_add]
      · have hki : k ≠ i := Ne.symm hik
        cases s k <;> simp [hik, hki]
    exact eq_sub_of_add_eq hsplit
  have houter : List.map (fun i =>
      (List.map (fun x : Option ℚ × (Fin d → ℕ) => (valOpt x.1 : ℝ) * monAct s x.2 t)
        (List.map (fun k => (mulOptOpt (some (ψ ^ (a + b + 2))) extra, pTwo i (a + 1) k (b + 1)))
          (act.filter (fun k => decide (i ≠ k))))).sum) act =
      List.map (fun i => C * (t i ^ (a + 1) * markSum s t (b + 1) - t i ^ ((a + 1) + (b + 1)))) act :=
    List.map_congr_left hinner
  rw [houter, sum_const_mul_list]
  have hsum : (act.map fun i => t i ^ (a + 1) * markSum s t (b + 1) - t i ^ ((a + 1) + (b + 1))).sum =
      markSum s t (a + 1) * markSum s t (b + 1) - markSum s t ((a + 1) + (b + 1)) := by
    change (((finList d).filter s).map _).sum = _
    rw [sum_filter_finList]
    unfold markSum
    rw [Finset.sum_mul]
    have hsub : (∑ i : Fin d, if s i = true then t i ^ (a + 1) * ∑ x : Fin d, (if s x = true then t x ^ (b + 1) else 0) - t i ^ ((a + 1) + (b + 1)) else 0) =
        ∑ i : Fin d, ((if s i = true then t i ^ (a + 1) else 0) * (∑ x : Fin d, if s x = true then t x ^ (b + 1) else 0) -
          (if s i = true then t i ^ ((a + 1) + (b + 1)) else 0)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      cases s i <;> simp
    rw [hsub, Finset.sum_sub_distrib]
  rw [hsum]
  have hC : C = (valOpt extra : ℝ) * ((ψ : ℝ) ^ (a + 1) * (ψ : ℝ) ^ (b + 1)) := by
    dsimp [C]
    rw [mulOptOpt_eq, valOpt, Rat.cast_mul, Rat.cast_pow, add_two_split, pow_add]
    ring
  rw [hC, pow_add]
  ring

private theorem evalSpecR_unit {d : ℕ} (s : Fin d → Bool) (t : Fin d → ℝ) :
    evalSpecR s t specUnit = 1 := by
  simp [evalSpecR, specUnit, valOpt, monSpec_zero]

private theorem evalSpecR_H {d : ℕ} (s : Fin d → Bool) (ψ : ℚ) (t : Fin d → ℝ) :
    evalSpecR s t (specH s ψ) = 1 - (ψ : ℝ) * markSum (fun i => !s i) t 1 := by
  unfold evalSpecR specH
  set sp := (finList d).filter (fun i => !s i)
  rw [List.map_cons, List.sum_cons, List.map_map]
  have h0 : (valOpt (none : Option ℚ) : ℝ) * monSpec s pZero t = 1 := by
    simp [valOpt, monSpec_zero]
  have hm : List.map ((fun b : Option ℚ × (Fin d → ℕ) => (valOpt b.1 : ℝ) * monSpec s b.2 t) ∘
      fun j => (some (-ψ), pOne j 1)) sp =
      List.map (fun j => (-(ψ : ℝ)) * t j ^ 1) sp := by
    refine List.map_congr_left fun j hj => ?_
    have hsj : s j = false := by simpa using (List.mem_filter.mp hj).2
    simp only [Function.comp_apply, valOpt, Rat.cast_neg, monSpec_one hsj]
  rw [h0, hm, sum_const_mul_list]
  change 1 + -(ψ : ℝ) * (((finList d).filter (fun i => !s i)).map fun j => t j ^ 1).sum = _
  rw [sum_filter_finList]
  unfold markSum
  ring

private theorem pairwise_finList (d : ℕ) : List.Pairwise (· < ·) (finList d) := by
  induction d with
  | zero => exact List.Pairwise.nil
  | succ d ih =>
    rw [finList, List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro k hk
      rcases List.mem_map.mp hk with ⟨j, _, rfl⟩
      exact Fin.succ_pos j
    · rw [List.pairwise_map]
      exact ih.imp fun h => Fin.succ_lt_succ_iff.mpr h

private theorem pairwise_lt_sq {α : Type*} [LinearOrder α] (L : List α) (hL : List.Pairwise (· < ·) L) (x : α → ℝ) :
    ((L.map x).sum) ^ 2 = (L.map fun j => x j ^ 2).sum +
      2 * (L.flatMap fun j => (L.filter (fun k => decide (j < k))).map fun k => x j * x k).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rcases List.pairwise_cons.mp hL with ⟨ha, has⟩
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.sum_append]
    have hhead : List.filter (fun k => decide (a < k)) (a :: as) = as := by
      rw [List.filter_cons]
      simp only [lt_irrefl, decide_false, Bool.false_eq_true, ite_false]
      exact List.filter_eq_self.mpr fun k hk => decide_eq_true (ha k hk)
    have htail : List.flatMap (fun j => List.map (fun k => x j * x k) (List.filter (fun k => decide (j < k)) (a :: as))) as =
        List.flatMap (fun j => List.map (fun k => x j * x k) (List.filter (fun k => decide (j < k)) as)) as := by
      refine List.flatMap_congr fun j hj => ?_
      rw [List.filter_cons]
      have hnot : decide (j < a) = false := decide_eq_false (not_lt.mpr (le_of_lt (ha j hj)))
      rw [hnot]; rfl
    rw [hhead, htail, sum_const_mul_list]
    calc (x a + (as.map x).sum) ^ 2
        = x a ^ 2 + ((as.map x).sum) ^ 2 + 2 * (x a * (as.map x).sum) := by ring
      _ = x a ^ 2 + ((as.map fun j => x j ^ 2).sum +
            2 * (as.flatMap fun j => (as.filter (fun k => decide (j < k))).map fun k => x j * x k).sum) +
            2 * (x a * (as.map x).sum) := by rw [ih has]
      _ = x a ^ 2 + (as.map fun j => x j ^ 2).sum +
            2 * (x a * (as.map x).sum +
              (as.flatMap fun j => (as.filter (fun k => decide (j < k))).map fun k => x j * x k).sum) := by ring

private theorem evalSpecR_F {d : ℕ} (s : Fin d → Bool) (ψ : ℚ) (t : Fin d → ℝ) :
    evalSpecR s t (specF s ψ) =
      (1 - (ψ : ℝ) * markSum (fun i => !s i) t 1) ^ 2 / 2 -
        (ψ : ℝ) ^ 2 * markSum (fun i => !s i) t 2 := by
  unfold evalSpecR specF
  set sp := (finList d).filter (fun i => !s i)
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, List.map_map, List.map_flatMap]
  have h0 : (valOpt (some (1 / 2 : ℚ)) : ℝ) * monSpec s pZero t = 1 / 2 := by
    simp [valOpt, monSpec_zero]
  have h1 : List.map ((fun b : Option ℚ × (Fin d → ℕ) => (valOpt b.1 : ℝ) * monSpec s b.2 t) ∘
      fun j => (some (-ψ), pOne j 1)) sp = List.map (fun j => (-(ψ : ℝ)) * t j ^ 1) sp := by
    refine List.map_congr_left fun j hj => ?_
    have hsj : s j = false := by simpa using (List.mem_filter.mp hj).2
    simp only [Function.comp_apply, valOpt, Rat.cast_neg, monSpec_one hsj]
  have h2 : List.map ((fun b : Option ℚ × (Fin d → ℕ) => (valOpt b.1 : ℝ) * monSpec s b.2 t) ∘
      fun j => (some (-(ψ ^ 2 / 2)), pOne j 2)) sp = List.map (fun j => (-((ψ : ℝ) ^ 2 / 2)) * t j ^ 2) sp := by
    refine List.map_congr_left fun j hj => ?_
    have hsj : s j = false := by simpa using (List.mem_filter.mp hj).2
    simp only [Function.comp_apply, valOpt, Rat.cast_neg, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, monSpec_one hsj]
  rw [sum_flatMap_eq]
  have h3 : List.map (fun j =>
      (List.map ((fun b : Option ℚ × (Fin d → ℕ) => (valOpt b.1 : ℝ) * monSpec s b.2 t) ∘
        fun k => (some (ψ ^ 2), pTwo j 1 k 1)) (sp.filter (fun k => decide (j < k)))).sum) sp =
      List.map (fun j => (ψ : ℝ) ^ 2 * ((sp.filter (fun k => decide (j < k))).map fun k => (t j ^ 1) * (t k ^ 1)).sum) sp := by
    refine List.map_congr_left fun j hj => ?_
    have hsj : s j = false := by simpa using (List.mem_filter.mp hj).2
    rw [← sum_const_mul_list]
    refine congrArg List.sum (List.map_congr_left fun k hk => ?_)
    have hk1 := List.mem_filter.mp hk
    have hsk : s k = false := by simpa using (List.mem_filter.mp hk1.1).2
    have hjk : j ≠ k := ne_of_lt (of_decide_eq_true hk1.2)
    simp only [Function.comp_apply, valOpt, Rat.cast_pow, monSpec_two hsj hsk hjk]
  rw [h0, h1, h2, h3, sum_const_mul_list, sum_const_mul_list, sum_const_mul_list, ← sum_flatMap_eq]
  have hp : List.Pairwise (· < ·) sp := (pairwise_finList d).filter _
  have hcr := pairwise_lt_sq sp hp (fun i => t i ^ 1)
  have hsq : (sp.map fun j => (t j ^ 1) ^ 2).sum = (sp.map fun j => t j ^ 2).sum := by
    refine congrArg List.sum (List.map_congr_left fun j _ => ?_); ring
  rw [hsq] at hcr
  have hm1 : (sp.map fun j => t j ^ 1).sum = markSum (fun i => !s i) t 1 := sum_filter_finList _ _
  have hm2 : (sp.map fun j => t j ^ 2).sum = markSum (fun i => !s i) t 2 := sum_filter_finList _ _
  rw [hm1, hm2]
  rw [hm1, hm2] at hcr
  have hcross : (sp.flatMap fun j => (sp.filter (fun k => decide (j < k))).map fun k => t j ^ 1 * t k ^ 1).sum =
      ((markSum (fun i => !s i) t 1) ^ 2 - markSum (fun i => !s i) t 2) / 2 := by
    have h' := eq_sub_of_add_eq' hcr.symm
    calc _ = (2 * (sp.flatMap fun j => (sp.filter (fun k => decide (j < k))).map fun k => t j ^ 1 * t k ^ 1).sum) / 2 := by ring
      _ = ((markSum (fun i => !s i) t 1) ^ 2 - markSum (fun i => !s i) t 2) / 2 := by rw [h']
  rw [hcross]
  ring

/-! ### Rational One-Factor Evaluations -/

private theorem zipIdx_succ {α : Type*} (xs : List α) (k : ℕ) :
    xs.zipIdx (k + 1) = (xs.zipIdx k).map fun z => (z.1, z.2 + 1) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => simp only [List.zipIdx_cons, List.map_cons, ih (k + 1)]

private theorem zipIdx_fst {α : Type*} (xs : List α) (k : ℕ) :
    (xs.zipIdx k).map Prod.fst = xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => simp only [List.zipIdx_cons, List.map_cons, ih (k + 1)]

private theorem range_succ_map (n : ℕ) : List.range (n + 1) = 0 :: (List.range n).map Nat.succ :=
  List.range_succ_eq_map

private theorem map_id_fn {α : Type*} (L : List α) : L.map (fun z => z) = L := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, ih]

private theorem sum_add_list {α : Type*} (L : List α) (f g : α → ℚ) :
    (L.map fun x => f x + g x).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem bumpAt_zero (w : WP) (ws : List WP) (p : ℕ) :
    bumpAt (w :: ws) 0 p = (w.1, w.2 + p) :: ws := by
  unfold bumpAt
  rw [List.zipIdx_cons, List.map_cons, zipIdx_succ ws 0, List.map_map]
  simp only [ite_true]
  congr 1
  have h : ((fun a : WP × ℕ => if a.2 = 0 then (a.1.1, a.1.2 + p) else a.1) ∘ fun z : WP × ℕ => (z.1, z.2 + 1)) =
      Prod.fst := by
    funext z; simp
  rw [h, zipIdx_fst]

private theorem bumpAt_succ (w : WP) (ws : List WP) (idx p : ℕ) :
    bumpAt (w :: ws) (idx + 1) p = w :: bumpAt ws idx p := by
  unfold bumpAt
  rw [List.zipIdx_cons, List.map_cons, zipIdx_succ ws 0, List.map_map]
  have hz : ¬((0 : ℕ) = idx + 1) := (Nat.succ_ne_zero idx).symm
  simp only [hz, ite_false]
  congr 1
  refine List.map_congr_left fun z _ => ?_
  simp only [Function.comp_apply, Nat.add_right_cancel_iff]

private theorem act_zero_eq (d : ℕ) (c : Fin d → ℕ) (s : Fin d → Bool) :
    selected d c pZero s = (actWords d c s).map fun x => (x, 0) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [selected, actWords]
    have hp : (fun i : Fin d => pZero i.succ) = pZero := rfl
    rw [hp, ih (fun i => c i.succ) (fun i => s i.succ)]
    cases s 0 <;> rfl

private theorem pOne_succ_comp {d : ℕ} (j : Fin d) (u : ℕ) :
    (fun i : Fin d => pOne j.succ u i.succ) = pOne j u := by
  funext i; simp [pOne, Fin.succ_inj]

private theorem pTwo_succ_comp {d : ℕ} (j k : Fin d) (u v : ℕ) :
    (fun i : Fin d => pTwo j.succ u k.succ v i.succ) = pTwo j u k v := by
  funext i; simp [pTwo, Fin.succ_inj]

private theorem act_one_list (d : ℕ) (c : Fin d → ℕ) (s : Fin d → Bool) (u : ℕ) :
    (((finList d).filter s).map fun i => selected d c (pOne i u) s) =
      (List.range (actWords d c s).length).map fun idx => bumpAt ((actWords d c s).map fun x => (x, 0)) idx u := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [finList, List.filter_cons, actWords]
    cases hs0 : s 0
    · simp only [Bool.false_eq_true, ite_false, List.filter_map, List.map_map]
      rw [← ih (fun i => c i.succ) (fun i => s i.succ)]
      refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_apply, selected, hs0, Bool.false_eq_true, ite_false, pOne_succ_comp]
    · simp only [ite_true, List.map_cons, List.filter_map, List.map_map, List.length_cons, range_succ_map]
      congr 1
      · simp only [selected, hs0, ite_true, pOne]
        have hp : (fun i : Fin d => if i.succ = (0 : Fin (d + 1)) then u else 0) = pZero := by
          funext i; simp [pZero, Fin.succ_ne_zero]
        rw [hp, act_zero_eq, bumpAt_zero]
        simp
      · have h1 : List.map ((fun i => selected (d + 1) c (pOne i u) s) ∘ Fin.succ)
            (List.filter (s ∘ Fin.succ) (finList d)) =
            List.map (fun ws => (c 0, 0) :: ws)
              (List.map (fun j => selected d (fun i => c i.succ) (pOne j u) (fun i => s i.succ))
                (List.filter (fun i => s i.succ) (finList d))) := by
          rw [List.map_map]
          refine List.map_congr_left fun j _ => ?_
          simp only [Function.comp_apply, selected, hs0, ite_true, pOne_succ_comp]
          simp [pOne, (Fin.succ_ne_zero j).symm]
        rw [h1, ih (fun i => c i.succ) (fun i => s i.succ), List.map_map]
        refine List.map_congr_left fun idx _ => ?_
        simp only [Function.comp_apply, bumpAt_succ]

private theorem act_two_sum (d : ℕ) (T : List WP → ℕ → ℚ) (c : Fin d → ℕ) (s : Fin d → Bool) (u v deg : ℕ) :
    (((finList d).filter s).flatMap fun i =>
      (((finList d).filter s).filter (fun k => decide (i ≠ k))).map fun k =>
        T (selected d c (pTwo i u k v) s) deg).sum =
      ((List.range (actWords d c s).length).map fun idx1 =>
        ((List.range (actWords d c s).length).map fun idx2 =>
          if idx1 = idx2 then 0 else T (bumpAt (bumpAt ((actWords d c s).map fun x => (x, 0)) idx1 u) idx2 v) deg).sum).sum := by
  induction d generalizing T with
  | zero => rfl
  | succ d ih =>
    simp only [finList, List.filter_cons, actWords]
    cases hs0 : s 0
    · simp only [Bool.false_eq_true, ite_false, List.filter_map]
      rw [← ih T (fun i => c i.succ) (fun i => s i.succ)]
      rw [List.flatMap_map, sum_flatMap_eq, sum_flatMap_eq]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      rw [List.map_map]
      have hne : ((fun k : Fin (d + 1) => decide (i.succ ≠ k)) ∘ Fin.succ) = (fun k => decide (i ≠ k)) := by
        funext k; simp [Fin.succ_inj]
      rw [hne]
      congr 1
      refine List.map_congr_left fun k _ => ?_
      simp only [Function.comp_apply, selected, hs0, Bool.false_eq_true, ite_false, pTwo_succ_comp]
    · simp only [ite_true, List.flatMap_cons, List.sum_append, List.filter_map, List.length_cons,
        range_succ_map, List.map_cons, List.sum_cons]
      let c' := fun i : Fin d => c i.succ
      let s' := fun i : Fin d => s i.succ
      let w' := actWords d c' s'
      let ws' := w'.map fun x => (x, 0)
      have hhead0 : List.filter (fun k : Fin (d + 1) => decide ((0 : Fin (d + 1)) ≠ k))
          (0 :: List.map Fin.succ (List.filter (s ∘ Fin.succ) (finList d))) =
          List.map Fin.succ (List.filter s' (finList d)) := by
        rw [List.filter_cons]
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
        refine List.filter_eq_self.mpr fun k hk => ?_
        rcases List.mem_map.mp hk with ⟨j, _, rfl⟩
        exact decide_eq_true (Fin.succ_ne_zero j).symm
      have hheadL : (List.map (fun k => T (selected (d + 1) c (pTwo 0 u k v) s) deg)
          (List.map Fin.succ (List.filter s' (finList d)))).sum =
          ((List.range w'.length).map fun idx2 => T ((c 0, u) :: bumpAt ws' idx2 v) deg).sum := by
        rw [List.map_map]
        have hm : List.map ((fun k => T (selected (d + 1) c (pTwo 0 u k v) s) deg) ∘ Fin.succ)
            (List.filter s' (finList d)) =
            List.map (fun ws => T ((c 0, u) :: ws) deg)
              (List.map (fun j => selected d c' (pOne j v) s') (List.filter s' (finList d))) := by
          rw [List.map_map]
          refine List.map_congr_left fun j _ => ?_
          simp only [Function.comp_apply, selected, hs0, ite_true]
          have hp : (fun i : Fin d => pTwo (0 : Fin (d + 1)) u j.succ v i.succ) = pOne j v := by
            funext i; simp [pTwo, pOne, Fin.succ_ne_zero, Fin.succ_inj]
          rw [hp]
          have hp0 : pTwo (0 : Fin (d + 1)) u j.succ v 0 = u := rfl
          rw [hp0]
        rw [hm, act_one_list d c' s' v, List.map_map]; rfl
      have hheadR : ((0 :: List.map Nat.succ (List.range w'.length)).map fun idx2 =>
          if 0 = idx2 then 0 else T (bumpAt (bumpAt ((c 0, 0) :: ws') 0 u) idx2 v) deg).sum =
          ((List.range w'.length).map fun idx2 => T ((c 0, u) :: bumpAt ws' idx2 v) deg).sum := by
        rw [List.map_cons, List.sum_cons, List.map_map]
        simp only [ite_true, zero_add]
        refine congrArg List.sum (List.map_congr_left fun idx2 _ => ?_)
        have h0 : ¬(0 = idx2 + 1) := (Nat.succ_ne_zero idx2).symm
        simp only [Function.comp_apply, Nat.succ_eq_add_one, h0, ite_false, bumpAt_zero, zero_add, bumpAt_succ]
      rw [hhead0, hheadL]
      change _ = ((0 :: List.map Nat.succ (List.range w'.length)).map fun idx2 =>
          if 0 = idx2 then 0 else T (bumpAt (bumpAt ((c 0, 0) :: ws') 0 u) idx2 v) deg).sum + _
      rw [hheadR]
      congr 1
      rw [List.flatMap_map, sum_flatMap_eq, List.map_map]
      have htailL : (List.map (fun x : Fin d =>
          (List.map (fun k => T (selected (d + 1) c (pTwo x.succ u k v) s) deg)
            (List.filter (fun k => decide (x.succ ≠ k))
              (0 :: List.map Fin.succ (List.filter (s ∘ Fin.succ) (finList d))))).sum)
          (List.filter (s ∘ Fin.succ) (finList d))).sum =
          (List.map (fun j : Fin d =>
            T ((c 0, v) :: selected d c' (pOne j u) s') deg +
            (List.map (fun k' : Fin d => T ((c 0, 0) :: selected d c' (pTwo j u k' v) s') deg)
              (List.filter (fun k' => decide (j ≠ k')) (List.filter s' (finList d)))).sum)
            (List.filter s' (finList d))).sum := by
        refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
        rw [List.filter_cons]
        have hj0 : decide (j.succ ≠ (0 : Fin (d + 1))) = true := decide_eq_true (Fin.succ_ne_zero j)
        rw [hj0]
        simp only [ite_true, List.map_cons, List.sum_cons, List.filter_map, List.map_map]
        congr 1
        · simp only [selected, hs0, ite_true]
          have hp : (fun i : Fin d => pTwo j.succ u 0 v i.succ) = pOne j u := by
            funext i; simp [pTwo, pOne, Fin.succ_ne_zero, Fin.succ_inj]
          rw [hp]
          have h0 : pTwo j.succ u 0 v 0 = v := by simp [pTwo, (Fin.succ_ne_zero j).symm]
          rw [h0]
        · have hne : ((fun k : Fin (d + 1) => decide (j.succ ≠ k)) ∘ Fin.succ) = (fun k' => decide (j ≠ k')) := by
            funext k'; simp [Fin.succ_inj]
          rw [hne]
          refine congrArg List.sum (List.map_congr_left fun k' _ => ?_)
          simp only [Function.comp_apply, selected, hs0, ite_true, pTwo_succ_comp]
          have h0 : pTwo j.succ u k'.succ v 0 = 0 := by
            simp [pTwo, (Fin.succ_ne_zero j).symm, (Fin.succ_ne_zero k').symm]
          rw [h0]
      change (List.map (fun x : Fin d =>
          (List.map (fun k => T (selected (d + 1) c (pTwo x.succ u k v) s) deg)
            (List.filter (fun k => decide (x.succ ≠ k))
              (0 :: List.map Fin.succ (List.filter (s ∘ Fin.succ) (finList d))))).sum)
          (List.filter (s ∘ Fin.succ) (finList d))).sum = _
      rw [htailL, sum_add_list (List.filter s' (finList d))
        (fun j => T ((c 0, v) :: selected d c' (pOne j u) s') deg)
        (fun j => (List.map (fun k' => T ((c 0, 0) :: selected d c' (pTwo j u k' v) s') deg)
          (List.filter (fun k' => decide (j ≠ k')) (List.filter s' (finList d)))).sum),
        ← sum_flatMap_eq]
      have hL1 : (List.map (fun j : Fin d => T ((c 0, v) :: selected d c' (pOne j u) s') deg) (List.filter s' (finList d))).sum =
          ((List.range w'.length).map fun idx1 => T ((c 0, v) :: bumpAt ws' idx1 u) deg).sum := by
        have hm : List.map (fun j : Fin d => T ((c 0, v) :: selected d c' (pOne j u) s') deg) (List.filter s' (finList d)) =
            List.map (fun ws => T ((c 0, v) :: ws) deg) (List.map (fun j => selected d c' (pOne j u) s') (List.filter s' (finList d))) := by
          rw [List.map_map]; rfl
        rw [hm, act_one_list d c' s' u, List.map_map]; rfl
      have hL2 := ih (fun ws dg => T ((c 0, 0) :: ws) dg) c' s'
      rw [hL1, hL2]
      have htailR : (List.map ((fun idx1 =>
          ((0 :: List.map Nat.succ (List.range w'.length)).map fun idx2 =>
            if idx1 = idx2 then 0 else T (bumpAt (bumpAt ((c 0, 0) :: ws') idx1 u) idx2 v) deg).sum) ∘ Nat.succ)
          (List.range w'.length)).sum =
          (List.map (fun idx1 =>
            T ((c 0, v) :: bumpAt ws' idx1 u) deg +
            ((List.range w'.length).map fun idx2 =>
              if idx1 = idx2 then 0 else T ((c 0, 0) :: bumpAt (bumpAt ws' idx1 u) idx2 v) deg).sum)
            (List.range w'.length)).sum := by
        refine congrArg List.sum (List.map_congr_left fun idx1 _ => ?_)
        simp only [Function.comp_apply, Nat.succ_eq_add_one, List.map_cons, List.sum_cons, List.map_map]
        have hz : ¬(idx1 + 1 = 0) := Nat.succ_ne_zero idx1
        simp only [hz, ite_false, bumpAt_succ, bumpAt_zero, zero_add]
        congr 1
        refine congrArg List.sum (List.map_congr_left fun idx2 _ => ?_)
        simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.add_right_cancel_iff, bumpAt_succ]
      change _ = (List.map ((fun idx1 =>
          ((0 :: List.map Nat.succ (List.range w'.length)).map fun idx2 =>
            if idx1 = idx2 then 0 else T (bumpAt (bumpAt ((c 0, 0) :: ws') idx1 u) idx2 v) deg).sum) ∘ Nat.succ)
          (List.range w'.length)).sum
      rw [htailR, sum_add_list (List.range w'.length)
        (fun idx1 => T ((c 0, v) :: bumpAt ws' idx1 u) deg)
        (fun idx1 => ((List.range w'.length).map fun idx2 =>
          if idx1 = idx2 then 0 else T ((c 0, 0) :: bumpAt (bumpAt ws' idx1 u) idx2 v) deg).sum)]

private theorem evalActQ_0 {d : ℕ} (T : List WP → ℕ → ℚ) (c : Fin d → ℕ) (s : Fin d → Bool)
    (ψ : ℚ) (extra : Option ℚ) (deg : ℕ) :
    evalActQ T c s deg (actList s ψ [] extra) =
      valOpt extra * sharedOf T (actWords d c s) (deg + 1) [] := by
  simp [evalActQ, actList, sharedOf, act_zero_eq]

private theorem evalActQ_1 {d : ℕ} (T : List WP → ℕ → ℚ) (c : Fin d → ℕ) (s : Fin d → Bool)
    (ψ : ℚ) (a : ℕ) (extra : Option ℚ) (deg : ℕ) :
    evalActQ T c s deg (actList s ψ [a] extra) =
      valOpt extra * ψ ^ (a + 1) * sharedOf T (actWords d c s) (deg + 1) [a] := by
  unfold evalActQ actList sharedOf
  rw [List.map_map]
  have hm : List.map ((fun x : Option ℚ × (Fin d → ℕ) => valOpt x.1 * T (selected d c x.2 s) (deg + 1)) ∘
      fun i => (mulOptOpt (some (ψ ^ (a + 1))) extra, pOne i (a + 1))) ((finList d).filter s) =
      List.map (fun i => valOpt (mulOptOpt (some (ψ ^ (a + 1))) extra) * T (selected d c (pOne i (a + 1)) s) (deg + 1))
        ((finList d).filter s) := rfl
  rw [hm, sum_const_mul_list]
  have hl : (List.map (fun i => T (selected d c (pOne i (a + 1)) s) (deg + 1)) ((finList d).filter s)) =
      List.map (fun ws => T ws (deg + 1)) (List.map (fun i => selected d c (pOne i (a + 1)) s) ((finList d).filter s)) := by
    rw [List.map_map]; rfl
  rw [hl, act_one_list d c s (a + 1), List.map_map, mulOptOpt_eq, valOpt]
  have hr : List.map ((fun ws => T ws (deg + 1)) ∘ fun idx => bumpAt (List.map (fun x => (x, 0)) (actWords d c s)) idx (a + 1))
      (List.range (actWords d c s).length) =
      List.map (fun i => T (bumpAt (List.map (fun c => (c, 0)) (actWords d c s)) i (a + 1)) (deg + 1))
        (List.range (actWords d c s).length) := rfl
  rw [hr]
  ring

private theorem evalActQ_2 {d : ℕ} (T : List WP → ℕ → ℚ) (c : Fin d → ℕ) (s : Fin d → Bool)
    (ψ : ℚ) (a b : ℕ) (extra : Option ℚ) (deg : ℕ) :
    evalActQ T c s deg (actList s ψ [a, b] extra) =
      valOpt extra * ψ ^ (a + b + 2) * sharedOf T (actWords d c s) (deg + 1) [a, b] := by
  unfold evalActQ actList sharedOf
  dsimp only
  rw [List.map_flatMap]
  have hm : (List.flatMap (fun i =>
      List.map (fun x : Option ℚ × (Fin d → ℕ) => valOpt x.1 * T (selected d c x.2 s) (deg + 1))
        (List.map (fun k => (mulOptOpt (some (ψ ^ (a + b + 2))) extra, pTwo i (a + 1) k (b + 1)))
          (((finList d).filter s).filter (fun k => decide (i ≠ k))))) ((finList d).filter s)) =
      List.map (fun z => valOpt (mulOptOpt (some (ψ ^ (a + b + 2))) extra) * z)
        (((finList d).filter s).flatMap fun i =>
          (((finList d).filter s).filter (fun k => decide (i ≠ k))).map fun k =>
            T (selected d c (pTwo i (a + 1) k (b + 1)) s) (deg + 1)) := by
    rw [List.map_flatMap]
    refine List.flatMap_congr fun i _ => ?_
    rw [List.map_map, List.map_map]; rfl
  rw [hm, sum_const_mul_list, map_id_fn, act_two_sum d T c s (a + 1) (b + 1) (deg + 1), mulOptOpt_eq, valOpt]
  ring

/-! ### Spectator Moment Identities -/

private theorem momentOf_empty (C : ℕ → ℕ → ℚ) (c0 : ℕ) (r : List ℕ) :
    momentOf C (c0 :: r) [] = C c0 0 * momentOf C r [] := by
  unfold momentOf
  rw [List.zipIdx_cons, List.map_cons, List.prod_cons, zipIdx_succ r 0, List.map_map]
  rfl

private theorem momentOf_zero_one (C : ℕ → ℕ → ℚ) (c0 : ℕ) (r : List ℕ) (v : ℕ) :
    momentOf C (c0 :: r) [(0, v)] = C c0 v * momentOf C r [] := by
  unfold momentOf
  rw [List.zipIdx_cons, List.map_cons, List.prod_cons, zipIdx_succ r 0, List.map_map]
  rfl

private theorem momentOf_succ_one (C : ℕ → ℕ → ℚ) (c0 : ℕ) (r : List ℕ) (idx v : ℕ) :
    momentOf C (c0 :: r) [(idx + 1, v)] = C c0 0 * momentOf C r [(idx, v)] := by
  unfold momentOf
  rw [List.zipIdx_cons, List.map_cons, List.prod_cons, zipIdx_succ r 0, List.map_map]
  congr 1
  congr 1
  refine List.map_congr_left fun z _ => ?_
  simp only [Function.comp_apply, List.filter, Nat.add_right_cancel_iff]
  cases decide (idx = z.2) <;> rfl

private theorem momentOf_zero_succ (C : ℕ → ℕ → ℚ) (c0 : ℕ) (r : List ℕ) (idx : ℕ) :
    momentOf C (c0 :: r) [(0, 1), (idx + 1, 1)] = C c0 1 * momentOf C r [(idx, 1)] := by
  unfold momentOf
  rw [List.zipIdx_cons, List.map_cons, List.prod_cons, zipIdx_succ r 0, List.map_map]
  congr 1
  congr 1
  refine List.map_congr_left fun z _ => ?_
  have hz0 : decide (0 = z.2 + 1) = false := decide_eq_false (Nat.succ_ne_zero z.2).symm
  simp only [Function.comp_apply, List.filter, hz0, Nat.add_right_cancel_iff]
  cases decide (idx = z.2) <;> rfl

private theorem momentOf_succ_succ (C : ℕ → ℕ → ℚ) (c0 : ℕ) (r : List ℕ) (idx1 idx2 : ℕ) :
    momentOf C (c0 :: r) [(idx1 + 1, 1), (idx2 + 1, 1)] = C c0 0 * momentOf C r [(idx1, 1), (idx2, 1)] := by
  unfold momentOf
  rw [List.zipIdx_cons, List.map_cons, List.prod_cons, zipIdx_succ r 0, List.map_map]
  congr 1
  congr 1
  refine List.map_congr_left fun z _ => ?_
  simp only [Function.comp_apply, List.filter, Nat.add_right_cancel_iff]
  cases decide (idx1 = z.2) <;> cases decide (idx2 = z.2) <;> rfl

private theorem spec_zero_eq (d : ℕ) (C : ℕ → ℕ → ℚ) (c : Fin d → ℕ) (s : Fin d → Bool) :
    otherOf C d c pZero s = momentOf C (specWords d c s) [] := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [otherOf, specWords]
    have hp : (fun i : Fin d => pZero i.succ) = pZero := rfl
    rw [hp, ih (fun i => c i.succ) (fun i => s i.succ)]
    cases s 0
    · simp only [Bool.false_eq_true, ite_false, momentOf_empty]; rfl
    · simp only [ite_true, one_mul]

private theorem spec_one_sum (d : ℕ) (C : ℕ → ℕ → ℚ) (c : Fin d → ℕ) (s : Fin d → Bool) (v : ℕ) :
    (((finList d).filter (fun i => !s i)).map fun j => otherOf C d c (pOne j v) s).sum =
      ((List.range (specWords d c s).length).map fun idx => momentOf C (specWords d c s) [(idx, v)]).sum := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [finList, List.filter_cons, specWords]
    cases hs0 : s 0
    · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons,
        List.filter_map, List.map_map, List.length_cons, range_succ_map]
      congr 1
      · simp only [otherOf, hs0, Bool.false_eq_true, ite_false, pOne, ite_true]
        have hp : (fun i : Fin d => if i.succ = (0 : Fin (d + 1)) then v else 0) = pZero := by
          funext i; simp [pZero, Fin.succ_ne_zero]
        rw [hp, spec_zero_eq, momentOf_zero_one]
      · have hL : (List.map ((fun j => otherOf C (d + 1) c (pOne j v) s) ∘ Fin.succ)
            (List.filter ((fun i => !s i) ∘ Fin.succ) (finList d))).sum =
            C (c 0) 0 * (List.map (fun j : Fin d => otherOf C d (fun i => c i.succ) (pOne j v) (fun i => s i.succ))
              (List.filter (fun i => !s i.succ) (finList d))).sum := by
          rw [← sum_const_mul_list]
          refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
          simp only [Function.comp_apply, otherOf, hs0, Bool.false_eq_true, ite_false, pOne_succ_comp]
          have h0 : pOne j.succ v 0 = 0 := by simp [pOne, (Fin.succ_ne_zero j).symm]
          rw [h0]
        have hR : (List.map ((fun idx => momentOf C (c 0 :: specWords d (fun i => c i.succ) (fun i => s i.succ)) [(idx, v)]) ∘ Nat.succ)
            (List.range (specWords d (fun i => c i.succ) (fun i => s i.succ)).length)).sum =
            C (c 0) 0 * ((List.range (specWords d (fun i => c i.succ) (fun i => s i.succ)).length).map fun idx =>
              momentOf C (specWords d (fun i => c i.succ) (fun i => s i.succ)) [(idx, v)]).sum := by
          rw [← sum_const_mul_list]
          refine congrArg List.sum (List.map_congr_left fun idx _ => ?_)
          simp only [Function.comp_apply, Nat.succ_eq_add_one, momentOf_succ_one]
        rw [hL, hR, ih (fun i => c i.succ) (fun i => s i.succ)]
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, List.filter_map, List.map_map]
      rw [← ih (fun i => c i.succ) (fun i => s i.succ)]
      refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
      simp only [Function.comp_apply, otherOf, hs0, ite_true, one_mul, pOne_succ_comp]

private theorem spec_two_sum (d : ℕ) (C : ℕ → ℕ → ℚ) (c : Fin d → ℕ) (s : Fin d → Bool) :
    (((finList d).filter (fun i => !s i)).flatMap fun j =>
      (((finList d).filter (fun i => !s i)).filter (fun k => decide (j < k))).map fun k =>
        otherOf C d c (pTwo j 1 k 1) s).sum =
      ((List.range (specWords d c s).length).map fun idx1 =>
        ((List.range (specWords d c s).length).map fun idx2 =>
          if idx1 < idx2 then momentOf C (specWords d c s) [(idx1, 1), (idx2, 1)] else 0).sum).sum := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [finList, List.filter_cons, specWords]
    cases hs0 : s 0
    · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false, List.flatMap_cons, List.sum_append,
        List.filter_map, List.length_cons, range_succ_map, List.map_cons, List.sum_cons]
      let c' := fun i : Fin d => c i.succ
      let s' := fun i : Fin d => s i.succ
      let r' := specWords d c' s'
      have hhead0 : List.filter (fun k : Fin (d + 1) => decide ((0 : Fin (d + 1)) < k))
          (0 :: List.map Fin.succ (List.filter ((fun i => !s i) ∘ Fin.succ) (finList d))) =
          List.map Fin.succ (List.filter (fun i => !s' i) (finList d)) := by
        rw [List.filter_cons]
        simp only [lt_irrefl, decide_false, Bool.false_eq_true, ite_false]
        refine List.filter_eq_self.mpr fun k hk => ?_
        rcases List.mem_map.mp hk with ⟨j, _, rfl⟩
        exact decide_eq_true (Fin.succ_pos j)
      have hheadL : (List.map (fun k => otherOf C (d + 1) c (pTwo 0 1 k 1) s)
          (List.map Fin.succ (List.filter (fun i => !s' i) (finList d)))).sum =
          C (c 0) 1 * ((List.range r'.length).map fun idx2 => momentOf C r' [(idx2, 1)]).sum := by
        rw [List.map_map, ← spec_one_sum d C c' s' 1, ← sum_const_mul_list]
        refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
        simp only [Function.comp_apply, otherOf, hs0, Bool.false_eq_true, ite_false]
        have hp : (fun i : Fin d => pTwo (0 : Fin (d + 1)) 1 j.succ 1 i.succ) = pOne j 1 := by
          funext i; simp [pTwo, pOne, Fin.succ_ne_zero, Fin.succ_inj]
        rw [hp]
        have hp0 : pTwo (0 : Fin (d + 1)) 1 j.succ 1 0 = 1 := rfl
        rw [hp0]
      have hheadR : ((0 :: List.map Nat.succ (List.range r'.length)).map fun idx2 =>
          if 0 < idx2 then momentOf C (c 0 :: r') [(0, 1), (idx2, 1)] else 0).sum =
          C (c 0) 1 * ((List.range r'.length).map fun idx2 => momentOf C r' [(idx2, 1)]).sum := by
        rw [List.map_cons, List.sum_cons, List.map_map, ← sum_const_mul_list]
        simp only [lt_irrefl, ite_false, zero_add]
        refine congrArg List.sum (List.map_congr_left fun idx2 _ => ?_)
        simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.zero_lt_succ, ite_true, momentOf_zero_succ]
      rw [hhead0, hheadL]
      change _ = ((0 :: List.map Nat.succ (List.range r'.length)).map fun idx2 =>
          if 0 < idx2 then momentOf C (c 0 :: r') [(0, 1), (idx2, 1)] else 0).sum + _
      rw [hheadR]
      congr 1
      rw [List.flatMap_map, sum_flatMap_eq, List.map_map]
      have htailL : (List.map (fun x : Fin d =>
          (List.map (fun k => otherOf C (d + 1) c (pTwo x.succ 1 k 1) s)
            (List.filter (fun k => decide (x.succ < k))
              (0 :: List.map Fin.succ (List.filter ((fun i => !s i) ∘ Fin.succ) (finList d))))).sum)
          (List.filter ((fun i => !s i) ∘ Fin.succ) (finList d))).sum =
          C (c 0) 0 * (((finList d).filter (fun i => !s' i)).flatMap fun j =>
            (((finList d).filter (fun i => !s' i)).filter (fun k => decide (j < k))).map fun k =>
              otherOf C d c' (pTwo j 1 k 1) s').sum := by
        rw [sum_flatMap_eq, ← sum_const_mul_list]
        refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
        rw [List.filter_cons]
        have hnot : decide (j.succ < (0 : Fin (d + 1))) = false :=
          decide_eq_false (not_lt.mpr (Fin.zero_le _))
        rw [hnot]
        simp only [Bool.false_eq_true, ite_false, List.filter_map, List.map_map]
        have hlt : ((fun k : Fin (d + 1) => decide (j.succ < k)) ∘ Fin.succ) = (fun k' => decide (j < k')) := by
          funext k'; simp [Fin.succ_lt_succ_iff]
        rw [hlt, ← sum_const_mul_list]
        refine congrArg List.sum (List.map_congr_left fun k' _ => ?_)
        simp only [Function.comp_apply, otherOf, hs0, Bool.false_eq_true, ite_false, pTwo_succ_comp]
        have h0 : pTwo j.succ 1 k'.succ 1 0 = 0 := by
          simp [pTwo, (Fin.succ_ne_zero j).symm, (Fin.succ_ne_zero k').symm]
        rw [h0]
      have htailR : (List.map ((fun idx1 =>
          ((0 :: List.map Nat.succ (List.range r'.length)).map fun idx2 =>
            if idx1 < idx2 then momentOf C (c 0 :: r') [(idx1, 1), (idx2, 1)] else 0).sum) ∘ Nat.succ)
          (List.range r'.length)).sum =
          C (c 0) 0 * ((List.range r'.length).map fun idx1 =>
            ((List.range r'.length).map fun idx2 =>
              if idx1 < idx2 then momentOf C r' [(idx1, 1), (idx2, 1)] else 0).sum).sum := by
        rw [← sum_const_mul_list]
        refine congrArg List.sum (List.map_congr_left fun idx1 _ => ?_)
        simp only [Function.comp_apply, Nat.succ_eq_add_one, List.map_cons, List.sum_cons, List.map_map]
        have hz : ¬(idx1 + 1 < 0) := Nat.not_lt_zero (idx1 + 1)
        simp only [hz, ite_false, zero_add]
        rw [← sum_const_mul_list]
        refine congrArg List.sum (List.map_congr_left fun idx2 _ => ?_)
        simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.add_lt_add_iff_right]
        by_cases h : idx1 < idx2
        · simp [h, momentOf_succ_succ]
        · simp [h]
      change (List.map (fun x : Fin d =>
          (List.map (fun k => otherOf C (d + 1) c (pTwo x.succ 1 k 1) s)
            (List.filter (fun k => decide (x.succ < k))
              (0 :: List.map Fin.succ (List.filter ((fun i => !s i) ∘ Fin.succ) (finList d))))).sum)
          (List.filter ((fun i => !s i) ∘ Fin.succ) (finList d))).sum =
        (List.map ((fun idx1 =>
          ((0 :: List.map Nat.succ (List.range r'.length)).map fun idx2 =>
            if idx1 < idx2 then momentOf C (c 0 :: r') [(idx1, 1), (idx2, 1)] else 0).sum) ∘ Nat.succ)
          (List.range r'.length)).sum
      rw [htailL, htailR, ih c' s']
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, List.filter_map]
      rw [← ih (fun i => c i.succ) (fun i => s i.succ)]
      rw [List.flatMap_map, sum_flatMap_eq, sum_flatMap_eq]
      congr 1
      refine List.map_congr_left fun j _ => ?_
      rw [List.map_map]
      have hlt : ((fun k : Fin (d + 1) => decide (j.succ < k)) ∘ Fin.succ) = (fun k => decide (j < k)) := by
        funext k; simp [Fin.succ_lt_succ_iff]
      rw [hlt]
      congr 1
      refine List.map_congr_left fun k _ => ?_
      simp only [Function.comp_apply, otherOf, hs0, ite_true, one_mul, pTwo_succ_comp]

private def specFVal (C : ℕ → ℕ → ℚ) (r : List ℕ) (ψ : ℚ) : ℚ :=
  let ids := List.range r.length
  let unit := momentOf C r []
  let lin := (ids.map fun i => momentOf C r [(i, 1)]).sum
  let sq := (ids.map fun i => momentOf C r [(i, 2)]).sum
  let cross := (ids.map fun i => (ids.map fun k => if i < k then momentOf C r [(i, 1), (k, 1)] else 0).sum).sum
  unit / 2 - ψ * lin + ψ ^ 2 * (cross - sq / 2)

private def specHVal (C : ℕ → ℕ → ℚ) (r : List ℕ) (ψ : ℚ) : ℚ :=
  momentOf C r [] - ψ * ((List.range r.length).map fun i => momentOf C r [(i, 1)]).sum

private theorem evalSpecQ_unit {d : ℕ} (C : ℕ → ℕ → ℚ) (c : Fin d → ℕ) (s : Fin d → Bool) :
    evalSpecQ C c s specUnit = momentOf C (specWords d c s) [] := by
  simp [evalSpecQ, specUnit, valOpt, spec_zero_eq]

private theorem evalSpecQ_H {d : ℕ} (C : ℕ → ℕ → ℚ) (c : Fin d → ℕ) (s : Fin d → Bool) (ψ : ℚ) :
    evalSpecQ C c s (specH s ψ) = specHVal C (specWords d c s) ψ := by
  unfold evalSpecQ specH specHVal
  set sp := (finList d).filter (fun i => !s i)
  rw [List.map_cons, List.sum_cons, List.map_map]
  have h0 : valOpt (none : Option ℚ) * otherOf C d c pZero s = momentOf C (specWords d c s) [] := by
    simp [valOpt, spec_zero_eq]
  have hm : List.map ((fun b : Option ℚ × (Fin d → ℕ) => valOpt b.1 * otherOf C d c b.2 s) ∘
      fun j => (some (-ψ), pOne j 1)) sp =
      List.map (fun j => (-ψ) * otherOf C d c (pOne j 1) s) sp := rfl
  rw [h0, hm, sum_const_mul_list, spec_one_sum d C c s 1]
  ring

private theorem evalSpecQ_F {d : ℕ} (C : ℕ → ℕ → ℚ) (c : Fin d → ℕ) (s : Fin d → Bool) (ψ : ℚ) :
    evalSpecQ C c s (specF s ψ) = specFVal C (specWords d c s) ψ := by
  unfold evalSpecQ specF specFVal
  set sp := (finList d).filter (fun i => !s i)
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, List.map_map]
  have h0 : valOpt (some (1 / 2 : ℚ)) * otherOf C d c pZero s = (1 / 2) * momentOf C (specWords d c s) [] := by
    simp [valOpt, spec_zero_eq]
  have h1 : List.map ((fun b : Option ℚ × (Fin d → ℕ) => valOpt b.1 * otherOf C d c b.2 s) ∘
      fun j => (some (-ψ), pOne j 1)) sp = List.map (fun j => (-ψ) * otherOf C d c (pOne j 1) s) sp := rfl
  have h2 : List.map ((fun b : Option ℚ × (Fin d → ℕ) => valOpt b.1 * otherOf C d c b.2 s) ∘
      fun j => (some (-(ψ ^ 2 / 2)), pOne j 2)) sp = List.map (fun j => (-(ψ ^ 2 / 2)) * otherOf C d c (pOne j 2) s) sp := rfl
  have h3 : (List.map (fun b : Option ℚ × (Fin d → ℕ) => valOpt b.1 * otherOf C d c b.2 s)
      (sp.flatMap fun j => (sp.filter (fun k => decide (j < k))).map fun k => (some (ψ ^ 2), pTwo j 1 k 1))) =
      List.map (fun z => ψ ^ 2 * z)
        (sp.flatMap fun j => (sp.filter (fun k => decide (j < k))).map fun k => otherOf C d c (pTwo j 1 k 1) s) := by
    rw [List.map_flatMap, List.map_flatMap]
    refine List.flatMap_congr fun j _ => ?_
    rw [List.map_map, List.map_map]; rfl
  rw [h0, h1, h2, h3, sum_const_mul_list, sum_const_mul_list, sum_const_mul_list, map_id_fn,
    spec_one_sum d C c s 1, spec_one_sum d C c s 2, spec_two_sum d C c s]
  ring

/-! ### Factored Block Evaluations (4-Variable Ring Steps Only) -/

private theorem deg_q2 (n x : ℕ) : n + x + 2 + 1 = x + (n + 1) + 2 := by ac_rfl
private theorem deg_q3 (n x : ℕ) : n + x + 3 + 1 = x + (n + 1) + 3 := by ac_rfl
private theorem deg_q4 (n a b : ℕ) : n + a + b + 4 + 1 = a + b + (n + 1) + 4 := by ac_rfl
private theorem deg_r2 (n x : ℕ) : n + x + 2 + 1 = (x + 1) + (n + 1) + 1 := by ac_rfl
private theorem deg_r3 (n x : ℕ) : n + x + 3 + 1 = (x + 2) + (n + 1) + 1 := by ac_rfl
private theorem deg_r4 (n a b : ℕ) : n + a + b + 4 + 1 = (a + b + 3) + (n + 1) + 1 := by ac_rfl

private theorem priceOf_base0 {d : ℕ} (s : Fin d → Bool) (T : List WP → ℕ → ℚ) (C : ℕ → ℕ → ℚ)
    (ψ θ : ℚ) (n : ℕ) (c : Fin d → ℕ) :
    priceOf T C (baseTerms s ψ θ [] n) c s =
      specFVal C (specWords d c s) ψ * sharedOf T (actWords d c s) (n + 1) [] +
      specHVal C (specWords d c s) ψ * θ / ((n + 1 : ℕ) + 1 : ℚ) * sharedOf T (actWords d c s) (n + 1 + 1) [] := by
  unfold baseTerms
  simp only [priceOf_append, priceOf_combine, evalActQ_0, evalSpecQ_F, evalSpecQ_H, valOpt]
  ring

private theorem priceOf_base1 {d : ℕ} (s : Fin d → Bool) (T : List WP → ℕ → ℚ) (C : ℕ → ℕ → ℚ)
    (ψ θ : ℚ) (a n : ℕ) (c : Fin d → ℕ) :
    priceOf T C (baseTerms s ψ θ [a] n) c s =
      ψ ^ (a + 1) * (specFVal C (specWords d c s) ψ * sharedOf T (actWords d c s) (n + 1) [a] +
        specHVal C (specWords d c s) ψ * θ / ((n + 1 : ℕ) + 1 : ℚ) * sharedOf T (actWords d c s) (n + 1 + 1) [a]) := by
  unfold baseTerms
  simp only [priceOf_append, priceOf_combine, evalActQ_1, evalSpecQ_F, evalSpecQ_H, valOpt]
  ring

private theorem priceOf_base2 {d : ℕ} (s : Fin d → Bool) (T : List WP → ℕ → ℚ) (C : ℕ → ℕ → ℚ)
    (ψ θ : ℚ) (a b n : ℕ) (c : Fin d → ℕ) :
    priceOf T C (baseTerms s ψ θ [a, b] n) c s =
      ψ ^ (a + b + 2) * (specFVal C (specWords d c s) ψ * sharedOf T (actWords d c s) (n + 1) [a, b] +
        specHVal C (specWords d c s) ψ * θ / ((n + 1 : ℕ) + 1 : ℚ) * sharedOf T (actWords d c s) (n + 1 + 1) [a, b]) := by
  unfold baseTerms
  simp only [priceOf_append, priceOf_combine, evalActQ_2, evalSpecQ_F, evalSpecQ_H, valOpt]
  ring

private theorem priceOf_single0 {d : ℕ} (s : Fin d → Bool) (T : List WP → ℕ → ℚ) (C : ℕ → ℕ → ℚ)
    (ψ : ℚ) (rad : ℕ → ℕ → ℚ) (x n : ℕ) (c : Fin d → ℕ) :
    priceOf T C (singleTerms s ψ rad x [] n) c s =
      specHVal C (specWords d c s) ψ * rad (x + 1) (n + 1) * sharedOf T (actWords d c s) (x + (n + 1) + 2) [] -
      momentOf C (specWords d c s) [] * (x : ℚ) / (2 * ((x : ℚ) + 2)) * rad (x + 2) (n + 1) *
        sharedOf T (actWords d c s) (x + (n + 1) + 3) [] := by
  unfold singleTerms
  simp only [priceOf_append, priceOf_combine, evalActQ_0, evalSpecQ_H, evalSpecQ_unit, valOpt]
  rw [congrArg (fun k => sharedOf T (actWords d c s) k []) (deg_q2 n x),
      congrArg (fun k => sharedOf T (actWords d c s) k []) (deg_q3 n x)]
  ring

private theorem priceOf_single1 {d : ℕ} (s : Fin d → Bool) (T : List WP → ℕ → ℚ) (C : ℕ → ℕ → ℚ)
    (ψ : ℚ) (rad : ℕ → ℕ → ℚ) (x y n : ℕ) (c : Fin d → ℕ) :
    priceOf T C (singleTerms s ψ rad x [y] n) c s =
      ψ ^ (y + 1) * (specHVal C (specWords d c s) ψ * rad (x + 1) (n + 1) * sharedOf T (actWords d c s) (x + (n + 1) + 2) [y] -
        momentOf C (specWords d c s) [] * (x : ℚ) / (2 * ((x : ℚ) + 2)) * rad (x + 2) (n + 1) *
          sharedOf T (actWords d c s) (x + (n + 1) + 3) [y]) := by
  unfold singleTerms
  simp only [priceOf_append, priceOf_combine, evalActQ_1, evalSpecQ_H, evalSpecQ_unit, valOpt]
  rw [congrArg (fun k => sharedOf T (actWords d c s) k [y]) (deg_q2 n x),
      congrArg (fun k => sharedOf T (actWords d c s) k [y]) (deg_q3 n x)]
  ring

private def realF {d : ℕ} (s : Fin d → Bool) (t : Fin d → ℝ) : ℝ :=
  (1 - (FrontierWords.psi : ℝ) * markSum (fun i => !s i) t 1) ^ 2 / 2 -
    (FrontierWords.psi : ℝ) ^ 2 * markSum (fun i => !s i) t 2

private def realH {d : ℕ} (s : Fin d → Bool) (t : Fin d → ℝ) : ℝ :=
  1 - (FrontierWords.psi : ℝ) * markSum (fun i => !s i) t 1

private def realBase {d : ℕ} (s : Fin d → Bool) (j : ℕ) (t : Fin d → ℝ) : ℝ :=
  realF s t * cap s j t + realH s t * (radial 0 j : ℝ) * cap s (0 + j + 1) t

private def realOne {d : ℕ} (s : Fin d → Bool) (j a : ℕ) (t : Fin d → ℝ) : ℝ :=
  realH s t * (radial (a + 1) j : ℝ) * cap s ((a + 1) + j + 1) t -
    (((a : ℚ) / (2 * ((a : ℚ) + 2)) : ℚ) : ℝ) * (radial (a + 2) j : ℝ) * cap s ((a + 2) + j + 1) t

private theorem values_base0 {d : ℕ} (s : Fin d → Bool) (n : ℕ) (t : Fin d → ℝ) :
    termValues (baseTerms s FrontierWords.psi θ [] n) s t = realBase s (n + 1) t := by
  unfold baseTerms realBase realF realH
  simp only [termValues_append, termValues_combine, evalActR_0, evalSpecR_F, evalSpecR_H,
    valOpt, radial_zero, zero_add]
  push_cast
  ring

private theorem values_base1 {d : ℕ} (s : Fin d → Bool) (a n : ℕ) (t : Fin d → ℝ) :
    termValues (baseTerms s FrontierWords.psi θ [a] n) s t =
      ((FrontierWords.psi : ℝ) ^ (a + 1) * markSum s t (a + 1)) * realBase s (n + 1) t := by
  unfold baseTerms realBase realF realH
  simp only [termValues_append, termValues_combine, evalActR_1, evalSpecR_F, evalSpecR_H,
    valOpt, radial_zero, zero_add]
  push_cast
  ring

private theorem values_base2 {d : ℕ} (s : Fin d → Bool) (a b n : ℕ) (t : Fin d → ℝ) :
    termValues (baseTerms s FrontierWords.psi θ [a, b] n) s t =
      (((FrontierWords.psi : ℝ) ^ (a + 1) * markSum s t (a + 1)) *
        ((FrontierWords.psi : ℝ) ^ (b + 1) * markSum s t (b + 1)) -
        (FrontierWords.psi : ℝ) ^ ((a + 1) + (b + 1)) * markSum s t ((a + 1) + (b + 1))) *
      realBase s (n + 1) t := by
  unfold baseTerms realBase realF realH
  simp only [termValues_append, termValues_combine, evalActR_2, evalSpecR_F, evalSpecR_H,
    valOpt, radial_zero, zero_add]
  push_cast
  ring

private theorem values_single0 {d : ℕ} (s : Fin d → Bool) (x n : ℕ) (t : Fin d → ℝ) :
    termValues (singleTerms s FrontierWords.psi radial x [] n) s t = realOne s (n + 1) x t := by
  unfold singleTerms realOne realH
  simp only [termValues_append, termValues_combine, evalActR_0, evalSpecR_H, evalSpecR_unit, valOpt]
  rw [congrArg (fun k => cap s k t) (deg_r2 n x),
      congrArg (fun k => cap s k t) (deg_r3 n x)]
  push_cast
  ring

private theorem values_single1 {d : ℕ} (s : Fin d → Bool) (x y n : ℕ) (t : Fin d → ℝ) :
    termValues (singleTerms s FrontierWords.psi radial x [y] n) s t =
      ((FrontierWords.psi : ℝ) ^ (y + 1) * markSum s t (y + 1)) * realOne s (n + 1) x t := by
  unfold singleTerms realOne realH
  simp only [termValues_append, termValues_combine, evalActR_1, evalSpecR_H, evalSpecR_unit, valOpt]
  rw [congrArg (fun k => cap s k t) (deg_r2 n x),
      congrArg (fun k => cap s k t) (deg_r3 n x)]
  push_cast
  ring

/-! ### Top-Level General Parametric Theorems -/

theorem algebra_genM0 {d : ℕ} (s : Fin d → Bool) (T : List WP → ℕ → ℚ) (C : ℕ → ℕ → ℚ)
    (ψ θ : ℚ) (β rad : ℕ → ℕ → ℚ) (n : ℕ) (c : Fin d → ℕ) :
    priceOf T C (genTerms s ψ θ β rad [] n) c s =
      partOf T C ψ θ β rad [] (n + 1) (actWords d c s) (specWords d c s) :=
  priceOf_base0 s T C ψ θ n c

theorem algebra_genM1 {d : ℕ} (s : Fin d → Bool) (T : List WP → ℕ → ℚ) (C : ℕ → ℕ → ℚ)
    (ψ θ : ℚ) (β rad : ℕ → ℕ → ℚ) (n a : ℕ) (c : Fin d → ℕ) :
    priceOf T C (genTerms s ψ θ β rad [a] n) c s =
      partOf T C ψ θ β rad [a] (n + 1) (actWords d c s) (specWords d c s) := by
  unfold genTerms
  rw [priceOf_append, priceOf_base1, priceOf_single0]
  rfl

theorem algebra_genM2 {d : ℕ} (s : Fin d → Bool) (T : List WP → ℕ → ℚ) (C : ℕ → ℕ → ℚ)
    (ψ θ : ℚ) (β rad : ℕ → ℕ → ℚ) (n a b : ℕ) (c : Fin d → ℕ) :
    priceOf T C (genTerms s ψ θ β rad [a, b] n) c s =
      partOf T C ψ θ β rad [a, b] (n + 1) (actWords d c s) (specWords d c s) := by
  unfold genTerms
  simp only [priceOf_append, priceOf_base2, priceOf_single1, priceOf_combine,
    evalActQ_0, evalSpecQ_unit, valOpt, deg_q4]
  have h4 : β (a + 1) (b + 1) * rad (a + b + 3) (n + 1) *
        sharedOf T (actWords d c s) (a + b + (n + 1) + 4) [] * momentOf C (specWords d c s) [] =
      momentOf C (specWords d c s) [] * β (a + 1) (b + 1) * rad (a + b + 3) (n + 1) *
        sharedOf T (actWords d c s) (a + b + (n + 1) + 4) [] := by ring
  rw [h4]
  rfl

theorem values_genM0 {d : ℕ} (s : Fin d → Bool) (n : ℕ) (t : Fin d → ℝ) :
    termValues (genTerms s FrontierWords.psi θ beta radial [] n) s t =
      realPart .empty (n + 1) s t :=
  values_base0 s n t

theorem values_genM1 {d : ℕ} (s : Fin d → Bool) (n a : ℕ) (t : Fin d → ℝ) :
    termValues (genTerms s FrontierWords.psi θ beta radial [a] n) s t =
      realPart (.one a) (n + 1) s t := by
  unfold genTerms
  rw [termValues_append, values_base1, values_single0]
  rfl

theorem values_genM2 {d : ℕ} (s : Fin d → Bool) (n a b : ℕ) (t : Fin d → ℝ) :
    termValues (genTerms s FrontierWords.psi θ beta radial [a, b] n) s t =
      realPart (.two a b) (n + 1) s t := by
  unfold genTerms
  simp only [termValues_append, values_base2, values_single1, termValues_combine,
    evalActR_0, evalSpecR_unit, valOpt, deg_r4, Rat.cast_mul, mul_one]
  unfold realPart realBase realOne realF realH
  rfl

#print axioms algebra_genM2
#print axioms values_genM2
end FrontierCubature
end
