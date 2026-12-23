import SynchronousBinary.Six.Analysis.SixMaskedDecomposition

/-! A constant interval using just one label measurement is the direct sum
over its labels of scalar Dirichlet compressions. The sector weights are the
original PVM traces; labels of zero trace require no exceptions. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1150000
noncomputable section
namespace SynchronousBinary.Six.Path.Sectors
open Finset Matrix MatrixAnalysis BlockTrace LogTrace Walls Real
open scoped Real Matrix.Norms.L2Operator MatrixOrder CStarAlgebra ComplexOrder Classical
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {m : ℕ}

def sector {p : A} (pr : IsStarProjection p) : CMatrix m →⋆ₙₐ[ℂ] Block (Fin m) A where
  toFun X := block (fun i j=>X i j • p)
  map_zero' := by apply CStarMatrix.ext; intro i j; change (0:ℂ) • p=0; rw [zero_smul]
  map_add' X Y := by apply CStarMatrix.ext; intro i j; change (X i j+Y i j) • p=X i j • p+Y i j • p; rw [add_smul]
  map_mul' X Y := by apply CStarMatrix.ext; intro i j; change (∑ k,X i k*Y k j) • p=∑ k,(X i k • p)*(Y k j • p); simp only [sum_smul,smul_mul_assoc,mul_smul_comm,smul_smul,pr.isIdempotentElem.eq,mul_comm (X i _) (Y _ j)]
  map_smul' c X := by apply CStarMatrix.ext; intro i j; change (c*X i j) • p=c • X i j • p; rw [smul_smul]
  map_star' X := by apply CStarMatrix.ext; intro i j; change star (X j i) • p=star (X j i • p); rw [star_smul,pr.isSelfAdjoint.star_eq]

lemma sector_disjoint {p q : A} (P : IsStarProjection p) (Q : IsStarProjection q) (dis : p*q=0) (x y : CMatrix m) : sector P x*sector Q y=0 := by
  apply CStarMatrix.ext; intro i j; change (∑ k,(x i k • p)*(y k j • q))=0; simp only [smul_mul_assoc,mul_smul_comm,dis,smul_zero,sum_const_zero]
lemma sector_trace (τ : A →ₚ[ℂ] ℂ) {p : A} (P : IsStarProjection p) (x : CMatrix m) (sa : IsSelfAdjoint x) :
    (∑ i,(τ (sector P x i i)).re)=x.trace.re*(τ p).re := by
  have sum : (∑ i,τ (sector P x i i))=x.trace*τ p := by change (∑ i,τ (x i i • p))=_; simp only [map_smul,smul_eq_mul,Matrix.trace,Matrix.diag_apply,sum_mul]
  rw [←Complex.re_sum,sum,Complex.mul_re]; have e := congrArg Matrix.trace sa.star_eq
  rw [Matrix.star_eq_conjTranspose,Matrix.trace_conjTranspose] at e; have im := congrArg Complex.im e; change -(x.trace).im=x.trace.im at im; have z : x.trace.im=0 := by linarith only [im]
  rw [z,zero_mul,sub_zero]

variable {I : Type} [Fintype I]
theorem sector_positive_sum (τ : A →ₚ[ℂ] ℂ) (F : Resolution I A) (h : I→CMatrix m) (sa : ∀ i,IsSelfAdjoint (h i)) :
    (∑ k,(τ ((∑ i,sector (F.isProj i) (h i))⁺ k k)).re)=∑ i,((h i)⁺).trace.re*(τ (F.proj i)).re := by
  let φ := fun i=>sector (m:=m) (F.isProj i)
  have pos (i) : (φ i (h i))⁺=φ i (h i)⁺ := (pos_natural _ _ (sa i)).symm
  have neg (i) : (φ i (h i))⁻=φ i (h i)⁻ := by rw [←CFC.posPart_neg,←map_neg,←CFC.posPart_neg]; exact (pos_natural _ _ (sa i).neg).symm
  have ex := posPart_orth_sum (fun i=>φ i (h i)) (fun i=>(sa i).map (φ i)) (fun k l ne i j=>by cases i <;> cases j <;> simpa only [if_true,if_false,Bool.false_eq_true,pos,neg] using sector_disjoint (F.isProj k) (F.isProj l) (F.orth k l ne) _ _)
  let t : A →L[ℝ] ℝ := ⟨realPartTrace τ.toLinearMap,Complex.continuous_re.comp (map_continuous τ)⟩
  change amp t (Fin m) (∑ i,φ i (h i))⁺=_; rw [ex,map_sum]; apply sum_congr rfl; intro i _; rw [pos]; exact sector_trace τ _ _ (CFC.posPart_nonneg _).isSelfAdjoint

end SynchronousBinary.Six.Path.Sectors
