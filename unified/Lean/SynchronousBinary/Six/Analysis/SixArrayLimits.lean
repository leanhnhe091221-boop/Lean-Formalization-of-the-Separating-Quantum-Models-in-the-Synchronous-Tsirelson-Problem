import SynchronousBinary.Six.Analysis.SixPVMLifts
import SynchronousBinary.Matrix.Analysis.MatrixAmplification

/-! Positive-part functional calculus for arbitrary block coefficient algebras,
including the sup-norm product of the matrix representatives. This gives exact
ultralimits rather than a dimension-dependent polynomial approximation. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 75000
set_option maxHeartbeats 1400000
noncomputable section
namespace SynchronousBinary.Six.Path
open Finset HilbertMatrix
open scoped CStarAlgebra ComplexOrder Classical
variable {I : Type*} [Fintype I] [DecidableEq I] {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]

def arrayPos (h : Matrix I I A) : Matrix I I A := (CStarMatrix.ofMatrixStarAlgEquiv : Matrix I I A ≃⋆ₐ[ℂ] CStarMatrix I I A).symm (CStarMatrix.ofMatrixStarAlgEquiv h)⁺
def arrayScore (τ : A →ₗ[ℝ] ℝ) (h : Matrix I I A) := ∑ i,τ (arrayPos h i i)
omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in
lemma pos_natural (ψ : A →⋆ₙₐ[ℂ] B) (x : A) (sa : IsSelfAdjoint x) : ψ x⁺=(ψ x)⁺ := by
  rw [CFC.posPart_def,CFC.posPart_def]; exact ψ.map_cfcₙ (·⁺ : ℝ → ℝ) x (by fun_prop) (by simp) (map_continuous ψ) sa (sa.map ψ)
lemma arrayPos_map (ψ : A →⋆ₙₐ[ℂ] B) (x : Matrix I I A) (sa : IsSelfAdjoint x) : arrayPos (matrixMap ψ x)=matrixMap ψ (arrayPos x) := by
  let L : Matrix I I A ≃⋆ₐ[ℂ] CStarMatrix I I A := CStarMatrix.ofMatrixStarAlgEquiv; let R : Matrix I I B ≃⋆ₐ[ℂ] CStarMatrix I I B := CStarMatrix.ofMatrixStarAlgEquiv
  let F : CStarMatrix I I A →⋆ₙₐ[ℂ] CStarMatrix I I B := R.toNonUnitalStarAlgHom.comp ((matrixMap ψ).comp L.symm.toNonUnitalStarAlgHom)
  have nat := pos_natural F (L x) (sa.map L.toStarAlgHom)
  have ex : F (L x)=R (matrixMap ψ x) := by change R (matrixMap ψ (L.symm (L x)))=_; rw [L.symm_apply_apply]
  rw [ex] at nat; exact R.symm_apply_eq.mpr nat.symm
lemma arrayScore_map (ψ : A →⋆ₙₐ[ℂ] B) (τ : A →ₗ[ℝ] ℝ) (σ : B →ₗ[ℝ] ℝ) (c : ℝ) (pres : ∀ z,σ (ψ z)=c*τ z) (x : Matrix I I A) (sa : IsSelfAdjoint x) : arrayScore σ (matrixMap ψ x)=c*arrayScore τ x := by
  rw [arrayScore,arrayScore,arrayPos_map ψ x sa,mul_sum]; exact sum_congr rfl (fun i _=>pres _)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {M : VonNeumannAlgebra V}
lemma arrays_agree (τ : M.toStarSubalgebra →ₗ[ℝ] ℝ) (x : Matrix I I M.toStarSubalgebra) (sa : IsSelfAdjoint x) : positiveScore τ x=arrayScore τ x := by
  let L := amplificationEquiv (I := I) M; let R : Matrix I I M.toStarSubalgebra ≃⋆ₐ[ℂ] CStarMatrix I I M.toStarSubalgebra := CStarMatrix.ofMatrixStarAlgEquiv
  let f := L.symm.trans R
  have h := pos_natural f.toNonUnitalStarAlgHom (L x) (sa.map L.toStarAlgHom)
  change R (L.symm (L x)⁺)=(R (L.symm (L x)))⁺ at h; rw [L.symm_apply_apply] at h
  have val : positiveMatrix M x=arrayPos x := R.toEquiv.eq_symm_apply.mpr h
  exact congrArg (fun h : Matrix I I M.toStarSubalgebra=>∑ i,τ (h i i)) val
end SynchronousBinary.Six.Path

namespace SynchronousBinary.Six.CornerMatrices
open MatrixAnalysis Flow SynchronousBinary.Six.Path Finset Filter
open scoped CStarAlgebra ComplexOrder Topology MatrixOrder Matrix.Norms.L2Operator Classical
variable {K : ℕ} (d : ℕ → ℕ) (hd : ∀ n,0<d n) (U : Ultrafilter ℕ)
def evaluate (n : ℕ) [NeZero (d n)] : MatrixOperatorProduct d hd →⋆ₐ[ℂ] CMatrix (d n) where
  toFun a := a n
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  commutes' _ := rfl
variable {I J : Type} [Fintype I] [Fintype J]
/-- Finite label sections are genuine PVMs in the bounded operator product.
Only the root varies with the matrix dimension. -/
def liftPVM {e : BoundedMatrixSequence d} (s : I → BoundedMatrixSequence d) (hp : ∀ i n,IsStarProjection ((s i).val n))
    (ho : ∀ i j,i≠j → ∀ n,(s i).val n*(s j).val n=0) (sum : ∀ n,∑ i,(s i).val n=e.val n) : CornerPVM ((matrixOperatorProductEquiv d hd).symm e) I := by
  let Q := (matrixOperatorProductEquiv d hd).symm
  have sp (i) : IsStarProjection (s i) := boundedProjectionSequence_isProjection d (s i).val (hp i)
  have sel : ∑ i,s i=e := by apply Subtype.ext; funext n; simpa only [AddSubmonoidClass.coe_finsetSum,Finset.sum_apply] using sum n
  refine ⟨fun i=>Q (s i),fun i=>(sp i).map Q.toStarAlgHom,fun {i j} ne=>?_,by rw [←map_sum,sel]⟩
  rw [←map_mul,show s i*s j=0 by apply Subtype.ext; exact funext (ho i j ne),map_zero]

/-- Ultralimit of the *exact* positive-part traces of amplified matrix paths.
The trace on the sites is the unnormalized sum. -/
lemma array_limit [∀ n,NeZero (d n)] (x : Matrix (Fin K) (Fin K) (MatrixOperatorProduct d hd)) (sa : IsSelfAdjoint x) :
    Tendsto (fun n=>arrayScore (mTrace (d n)) (matrixMap (evaluate d hd n).toNonUnitalStarAlgHom x)) (U : Filter ℕ)
      (𝓝 (arrayScore (realPartTrace (matrixFinitePositiveTrace d hd U).toLinearMap) (matrixMap (matrixProductToFinite d hd U).toNonUnitalStarAlgHom x))) := by
  let _ := CStarAlgebra.spectralOrder (MatrixOperatorProduct d hd)
  let _ := CStarAlgebra.spectralOrderedRing (MatrixOperatorProduct d hd)
  let Q := matrixOperatorProductEquiv d hd
  have read (b : MatrixOperatorProduct d hd) : Tendsto (fun n=>mTrace (d n) (b n)) (U : Filter ℕ) (𝓝 ((realPartTrace (matrixFinitePositiveTrace d hd U).toLinearMap) (matrixProductToFinite d hd U b))) := by
    have h := (Complex.continuous_re.continuousAt.tendsto.comp (matrixFinite_representative_trace_tendsto d hd U (Q b)))
    simp only [mTrace_norm,matrixProductToFinite_apply]; change Tendsto (fun n=>(normalizedTrace (b n)).re) _ (𝓝 ((matrixFiniteTrace d hd U) ((matrixFiniteEmbedding d hd U) (matrixQuotientMk d _ (Q b)))).re)
    exact h
  simp only [arrayScore,arrayPos_map _ _ sa]; exact tendsto_finsetSum univ (fun i _=>read (arrayPos x i i))
end SynchronousBinary.Six.CornerMatrices
