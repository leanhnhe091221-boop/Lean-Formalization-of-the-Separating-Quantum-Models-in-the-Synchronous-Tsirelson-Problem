import SynchronousBinary.Six.Clocks.SixRotationBounds
import SynchronousBinary.Matrix.Estimates.NormalizedTraceEstimates

/-! Exact tracial identities in the rotation calculation. The resonance score is
written in a projection-test convention. The `a,b` cost is already expanded in
the two partitions; only their *own* rows are assumed orthogonal. -/
noncomputable section
namespace SynchronousBinary.Six.Rotation
open MatrixAnalysis
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {I J A : Type*} [Fintype I] [Fintype J] [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]

def mixedScore (τ : A →ₗ[ℝ] ℝ) (F : Resolution I A) (E : Resolution J A) (p : A)
    (a x l : I → ℝ) (b y r : J → ℝ) :=
  -(∑ i,∑ j,(a i-b j)^2*τ (F.proj i*E.proj j)) + (∑ i,x i*τ (p*F.proj i)) +
    (∑ j,y j*τ (p*E.proj j)) + (∑ i,l i*τ (F.proj i)) + ∑ j,r j*τ (E.proj j)

/-- Finite-dimensional comparison in the resonance score. -/
def ResonanceComparison : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (a x l : I → ℝ) (b y r : J → ℝ) (M : FiniteModel)
    (F : Resolution I M.algebra.toStarSubalgebra) (E : Resolution J M.algebra.toStarSubalgebra) (p : M.algebra.toStarSubalgebra),
    IsStarProjection p → ∀ B : ℝ, B < mixedScore (realPartTrace M.trace.toLinearMap) F E p a x l b y r →
    ∃ d : ℕ, 0<d ∧ ∃ (F' : Resolution I (CMatrix d)) (E' : Resolution J (CMatrix d)) (p' : CMatrix d),
      IsStarProjection p' ∧ B < mixedScore (mTrace d) F' E' p' a x l b y r

def marginal (τ : A →ₗ[ℝ] ℝ) (F : Resolution I A) (p : A) (l c : I → ℝ) :=
  (∑ i,l i*τ (p*F.proj i)) - ∑ i,c i*τ (F.proj i)

def Tblock [DecidableEq I] (F E : Resolution I A) (s : ℝ) (i j : I) : A :=
  if i=j then 0 else s⁻¹ • (F.proj i*E.proj j)

def testBlock (F E : Resolution I A) (p : A) (i j : I) := F.proj i*p*E.proj j

def crossCost [DecidableEq I] (τ : A →ₗ[ℝ] ℝ) (F E : Resolution I A) (p : A) (c : Moments I) (f : I → ℝ) (s : ℝ) :=
  total (fun i j => -c i j*τ (star (Tblock F E s i j)*Tblock F E s i j) +
    2*(f i-f j)*τ (star (testBlock F E p i j)*Tblock F E s i j))

omit [StarModule ℝ A] in
lemma pair_gram (τ : A →ₗ[ℝ] ℝ) (tr : ∀ a b,τ (a*b)=τ (b*a)) (x y : A) (hx : IsStarProjection x) (hy : IsStarProjection y) :
    τ (star (x*y)*(x*y)) = τ (x*y) := by
  rw [star_mul,hx.isSelfAdjoint.star_eq,hy.isSelfAdjoint.star_eq,mul_assoc,← mul_assoc x x,hx.isIdempotentElem.eq,
    tr y,mul_assoc,hy.isIdempotentElem.eq]

omit [StarModule ℝ A] in
lemma tester_pair (τ : A →ₗ[ℝ] ℝ) (tr : ∀ a b,τ (a*b)=τ (b*a)) (x y p : A) (hx : IsStarProjection x)
    (hy : IsStarProjection y) (hp : IsSelfAdjoint p) : τ (star (x*p*y)*(x*y)) = τ (p*x*y) := by
  simp only [star_mul,hx.isSelfAdjoint.star_eq,hy.isSelfAdjoint.star_eq,hp.star_eq]
  calc _ = τ (y*(p*(x*x)*y)) := by simp only [mul_assoc]
       _ = τ ((p*x*y)*y) := by rw [hx.isIdempotentElem.eq,tr y]
       _ = _ := by rw [mul_assoc (p*x),hy.isIdempotentElem.eq]

omit [StarModule ℝ A] in
lemma test_gram (τ : A →ₗ[ℝ] ℝ) (tr : ∀ a b,τ (a*b)=τ (b*a)) (x y p : A) (hx : IsStarProjection x)
    (hy : IsStarProjection y) (hp : IsSelfAdjoint p) : τ (star (x*p*y)*(x*p*y)) = τ (p*x*p*y) := by
  simp only [star_mul,hx.isSelfAdjoint.star_eq,hy.isSelfAdjoint.star_eq,hp.star_eq]
  calc _ = τ (y*(p*(x*x)*p*y)) := by simp only [mul_assoc]
       _ = τ ((p*x*p*y)*y) := by rw [hx.isIdempotentElem.eq,tr y]
       _ = _ := by rw [mul_assoc (p*x*p),hy.isIdempotentElem.eq]

omit [StarModule ℝ A] in
private lemma split_f (τ : A →ₗ[ℝ] ℝ) (F E : Resolution I A) (p : A) (f : I → ℝ) :
    (∑ i,∑ j,(f i-f j)*τ (p*F.proj i*E.proj j)) =
    (∑ i,f i*τ (p*F.proj i)) - ∑ j,f j*τ (p*E.proj j) := by
  simp only [sub_mul,Finset.sum_sub_distrib]
  congr 1
  · simp only [← Finset.mul_sum,← map_sum,← Finset.mul_sum,E.total,mul_one]
  · rw [Finset.sum_comm]; simp only [← Finset.mul_sum,← map_sum,← Finset.sum_mul,← Finset.mul_sum,F.total,mul_one]

/-- Exact equality before the limit; in particular the first-order signed
pairing does not require F and E to commute. -/
theorem mixedScore_rotation [DecidableEq I] (τ : A →ₗ[ℝ] ℝ) (tr : ∀ a b,τ (a*b)=τ (b*a))
    (F E : Resolution I A) (p : A) (hp : IsStarProjection p) (a b f l r : I → ℝ)
    (c : Moments I) (dc : ∀ i,c i i=0) (u v : I → ℝ) (sep : ∀ i j,c i j=(a i-b j)^2+u i+v j)
    (s : ℝ) (hs : s≠0) :
    mixedScore τ F E p a (fun i => 2*s*f i+s^2*l i) (fun i => -u i-s^2*r i)
      b (fun i => -2*s*f i) (fun i => -v i) = s^2*(crossCost τ F E p c f s + marginal τ F p l r) := by
  have parts (i j) : s^2*(-c i j*τ (star (Tblock F E s i j)*Tblock F E s i j)
      +2*(f i-f j)*τ (star (testBlock F E p i j)*Tblock F E s i j)) =
      -c i j*τ (F.proj i*E.proj j)+2*s*((f i-f j)*τ (p*F.proj i*E.proj j)) := by
    by_cases e : i=j
    · subst j; simp [Tblock,dc]
    · simp only [Tblock,if_neg e,testBlock,star_smul,star_trivial,smul_mul_assoc,mul_smul_comm,
        map_smul,smul_eq_mul,pair_gram τ tr _ _ (F.isProj _) (E.isProj _),tester_pair τ tr _ _ _ (F.isProj _) (E.isProj _) hp.isSelfAdjoint]
      field_simp
  have cost : total (fun i j => c i j*τ (F.proj i*E.proj j)) = (∑ i,∑ j, (a i-b j)^2*τ (F.proj i*E.proj j)) +
      (∑ i,u i*τ (F.proj i)) + ∑ j,v j*τ (E.proj j) := by
    simp only [total,sep,add_mul,Finset.sum_add_distrib,← Finset.mul_sum,← map_sum,← Finset.mul_sum,E.total,mul_one]
    congr 1
    rw [Finset.sum_comm (f := fun i j => v j*τ (F.proj i*E.proj j))]
    simp only [← Finset.mul_sum,← map_sum,← Finset.sum_mul,F.total,one_mul]
  have eq : s^2*crossCost τ F E p c f s = -(total (fun i j => c i j*τ (F.proj i*E.proj j))) +
      2*s*((∑ i,f i*τ (p*F.proj i)) - ∑ i,f i*τ (p*E.proj i)) := by
    rw [← split_f τ F E p f]
    unfold crossCost total
    simp only [Finset.mul_sum,parts]
    simp only [Finset.sum_add_distrib,neg_mul,Finset.sum_neg_distrib]
  rw [mul_add,eq,cost]
  simp only [mixedScore,marginal,sub_mul,neg_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
    Finset.sum_add_distrib,mul_sub,Finset.mul_sum,mul_assoc]
  ring

end SynchronousBinary.Six.Rotation
