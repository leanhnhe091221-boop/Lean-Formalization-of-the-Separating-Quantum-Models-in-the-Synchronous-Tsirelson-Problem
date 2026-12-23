import SynchronousBinary.Six.Analysis.SixDeletionDeterminant

/-! Exact finite-interval interaction: after cancelling the two independent
single-sided changes, only determinants of the three *compressed free
resolvents* remain. Requires no tracial dimension bound and no commutation
between the two underlying label families. -/
noncomputable section
namespace SynchronousBinary.Six.Path.LogTrace
open Real Set MeasureTheory
open scoped Real ComplexOrder CStarAlgebra Ring
variable {A : Type*} [CStarAlgebra A] [Nontrivial A] [PartialOrder A] [StarOrderedRing A]
def compressed (p h : A) (y : ℝ) := fill p (shift h y)⁻¹ʳ

omit [Nontrivial A] [PartialOrder A] [StarOrderedRing A] in
lemma trace_remove (τ : A →L[ℝ] ℝ) (cyc : ∀ a b,τ (a*b)=τ (b*a)) {p : A} (pr : IsStarProjection p) (h : A) :
    τ (remove p h)=τ h-τ (p*h) := by
  rw [remove,cyc _ (1-p),←mul_assoc,pr.one_sub.isIdempotentElem.eq,sub_mul,one_mul,map_sub]

theorem compressed_integral (τ : A →L[ℝ] ℝ) (cyc : ∀ a b,τ (a*b)=τ (b*a)) (herm : ∀ a,τ (star a)=τ a)
    {p q h : A} (P : IsStarProjection p) (Q : IsStarProjection q) (ort : p*q=0) (sa : IsSelfAdjoint h) :
    τ (remove (p+q) h)⁺-τ (remove p h)⁺-τ (remove q h)⁺+τ h⁺ =
      (∫ y in Ioi 0,determinant τ (compressed (p+q) h y)-determinant τ (compressed p h y)-determinant τ (compressed q h y))/π := by
  let R := P.add Q ort
  have cancel : τ (remove (p+q) h)-τ (remove p h)-τ (remove q h)+τ h=0 := by rw [trace_remove τ cyc R,trace_remove τ cyc P,trace_remove τ cyc Q,add_mul,map_add]; ring
  rw [mixed_determinants τ _ _ _ _ (remove_sa _ _ R sa) (remove_sa _ _ P sa) (remove_sa _ _ Q sa) sa cancel]
  congr 1; apply setIntegral_congr_fun measurableSet_Ioi; intro y hy
  have r := deletion τ cyc herm R sa (mem_Ioi.mp hy); rw [map_add,mul_add] at r
  have p' := deletion τ cyc herm P sa (mem_Ioi.mp hy); have q' := deletion τ cyc herm Q sa (mem_Ioi.mp hy)
  dsimp only [compressed]; linarith only [r,p',q']

end SynchronousBinary.Six.Path.LogTrace
