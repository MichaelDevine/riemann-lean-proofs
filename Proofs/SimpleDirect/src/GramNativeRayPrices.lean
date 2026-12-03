/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramBaseFactors
open scoped BigOperators
noncomputable section
namespace FortyBoxGram.Series
open Physical FortyBoxMarked

def iWeight (a b c : ℤ) : ℚ := (b:ℚ)/(((a+b)*(b+c):ℤ):ℚ)
def jWeight (a b : ℤ) : ℚ := 1/((a+b:ℤ):ℚ)

private theorem price_extraction (p : FortyBoxGram.Sum) (k : ℤ) (n m j : ℕ) (θ : ℚ) :
    ((expCoeff k n p).map (evalTerm m j θ)).sum=priced m j θ (PowerSeries.coeff n (series p*exponential k)) := by
  have h (t) (ht : t∈expCoeff k n p) : t.degree=0 := by
    rcases List.mem_map.mp ht with ⟨a,_,ha⟩
    rw [←ha]
  rw [←price_zero _ h,exp_coeff,PowerSeries.coeff_zero_C]

theorem i_native_price (l r : Label) (ls rs : List ℕ) (i j : ℕ) (θ : ℚ) (a b c k : ℤ)
    (H : markedProduct l r (qI a b c)=matchingModel ls rs (physicalLeft (qI a b c))
      (physicalRight (qI a b c)) (physicalPair (qI a b c))) :
    ((iPart a b c k ls rs).map (evalTerm (i+1) (j+1) θ)).sum=
      iWeight a b c*evalRays l r i j 4 θ k (qI a b c) (qL b) (qR a c) := by
  let X := linearShift true b
  let Y := linearShift false a
  let Z := linearShift false c
  let M := matchings ls rs (leftMark b) (FortyBoxGram.rightI a c)
  let D := atom (iWeight a b c) 0 0 (-1) (-1)
  let C := markedProduct l r (qI a b c)
  have hm : eq4 (series M) C := by
    dsimp only [M,C]; rw [H]; exact i_matching ls rs a b c
  have h1 : eq4 (series (times X (times Y Z))) (series X*(series Y*series Z)) :=
    eq4_trans (series_times _ _) (eq4_mul (eq4_refl _) (series_times Y Z))
  have h2 : eq4 (series (times D (times X (times Y Z)))) (series D*(series X*(series Y*series Z))) :=
    eq4_trans (series_times _ _) (eq4_mul (eq4_refl _) h1)
  have h3 : eq4 (series (times (times D (times X (times Y Z))) M)*exponential k)
      (series D*(series X*(series Y*series Z))*C*exponential k) :=
    eq4_mul (eq4_trans (series_times _ _) (eq4_mul h2 hm)) (eq4_refl _)
  have h4 : series D*(series X*(series Y*series Z))*C*exponential k=
      scalar (iWeight a b c)*(core k (qL b) (qR a c)*C) := by
    dsimp only [D,X,Y,Z,core]
    rw [pref_i,left_linear,←right_quadratic]; ring
  change ((expCoeff k 4 (times (times D (times X (times Y Z))) M)).map _).sum=_
  rw [price_extraction,h3 4 (by omega),h4,scalar,PowerSeries.coeff_C_mul,priced_scalar,eval_factorized]

theorem j_native_price (l r : Label) (ls rs : List ℕ) (i j : ℕ) (θ : ℚ) (a b k : ℤ)
    (H : markedProduct l r (qJ b a)=matchingModel ls rs (physicalLeft (qJ b a))
      (physicalRight (qJ b a)) (physicalPair (qJ b a))) :
    ((jPart a b k ls rs).map (evalTerm (i+1) (j+1) θ)).sum=
      jWeight a b*evalRays l r i j 3 θ k (qJ b a) (qL b) (qL a) := by
  let X := linearShift true b
  let Y := linearShift false a
  let M := matchings ls rs (leftMark b) (rightJ a)
  let D := atom (jWeight a b) 0 0 0 (-1)
  let C := markedProduct l r (qJ b a)
  have hm : eq4 (series M) C := by
    dsimp only [M,C]; rw [H]; exact j_matching ls rs a b
  have h2 : eq4 (series (times D (times X Y))) (series D*(series X*series Y)) :=
    eq4_trans (series_times _ _) (eq4_mul (eq4_refl _) (series_times _ _))
  have h3 : eq4 (series (times (times D (times X Y)) M)*exponential k)
      (series D*(series X*series Y)*C*exponential k) :=
    eq4_mul (eq4_trans (series_times _ _) (eq4_mul h2 hm)) (eq4_refl _)
  have h4 : series D*(series X*series Y)*C*exponential k=scalar (jWeight a b)*(core k (qL b) (qL a)*C) := by
    dsimp only [D,X,Y,core]
    rw [pref_j,left_linear,right_linear]; ring
  change ((expCoeff k 3 (times (times D (times X Y)) M)).map _).sum=_
  rw [price_extraction,h3 3 (by omega),h4,scalar,PowerSeries.coeff_C_mul,priced_scalar,eval_factorized]
end FortyBoxGram.Series
end
