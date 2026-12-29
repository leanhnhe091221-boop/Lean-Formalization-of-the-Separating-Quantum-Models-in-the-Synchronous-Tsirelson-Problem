import SynchronousBinary.Tsirelson.ExtendGeometry
import SynchronousBinary.TracialGNSRight
import SynchronousBinary.MatrixNormControlledRepresentatives
import SynchronousBinary.MatrixBoundedTraceBall

/-! Geometry for a tracial GNS representation and the tracial matrix
quotient. Closedness of the bounded trace ball gives actual quotient
elements as the limits of Cauchy sequences of unitaries. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.Extend
open Filter MatrixAnalysis TracialGNS
open scoped Topology ComplexOrder

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ)

def vector : A →ₗ[ℂ] τ.GNS :=
  (UniformSpace.Completion.toComplₗᵢ : τ.PreGNS →ₗᵢ[ℂ] τ.GNS).toLinearMap.comp
    τ.toPreGNS.toLinearMap

theorem source_geometry (htr : ∀ a b, τ (a*b)=τ (b*a)) :
    Geometry τ.toLinearMap (vector τ) := by
  refine ⟨?_, htr, ?_⟩
  · intro a b
    exact UniformSpace.Completion.inner_coe (𝕜 := ℂ) (τ.toPreGNS a) (τ.toPreGNS b)
  · intro x
    refine ⟨τ.gnsStarAlgHom x, fun y => ?_⟩
    change τ.gnsStarAlgHom x (τ.toPreGNS y : τ.GNS) = (τ.toPreGNS (x*y) : τ.GNS)
    rw [← left_vacuum, ← left_vacuum, map_mul]
    rfl

variable (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) (U : Ultrafilter ℕ)

theorem target_geometry :
    Geometry (matrixUltratraceLinear d hd U) (matrixHilbertEmbedding d hd U) :=
  ⟨matrixHilbertEmbedding_inner d hd U, matrixUltratrace_mul_comm d hd U,
   fun x => ⟨matrixLeftRepresentation d hd U x, matrixLeftRepresentation_apply d hd U x⟩⟩

theorem unitary_in_ball (v : unitary (MatrixTracialQuotient d (U : Filter ℕ))) :
    matrixHilbertEmbedding d hd U v.val ∈ matrixBoundedTraceBall d hd U 2 := by
  let F := matrixLeftRepresentation d hd U
  have hu : F v.val ∈ unitary _ := by
    constructor
    · rw [← map_star, ← map_mul, v.property.1, map_one]
    · rw [← map_star, ← map_mul, v.property.2, map_one]
  have h : ‖F v.val‖ ≤ 1 := by
    rw [← mul_one (F v.val), CStarRing.norm_mem_unitary_mul _ hu]
    exact ContinuousLinearMap.norm_id_le
  obtain ⟨B, hb, he⟩ := exists_matrixRepresentative_bounded d hd U v.val 1 zero_le_one h
  refine ⟨B, fun n => ?_, congrArg _ he⟩
  simpa using hb n

theorem complete_on_unitaries (hU : (U : Filter ℕ) ≤ atTop)
    (v : ℕ → unitary (MatrixTracialQuotient d (U : Filter ℕ)))
    (h : CauchySeq (fun n => matrixHilbertEmbedding d hd U (v n).val)) :
    ∃ b, Tendsto (fun n => matrixHilbertEmbedding d hd U (v n).val) atTop
      (𝓝 (matrixHilbertEmbedding d hd U b)) := by
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete h
  have hm := (matrixBoundedTraceBall_isClosed d hd U hU 2 (by norm_num)).mem_of_tendsto
    hx (Eventually.of_forall fun n => unitary_in_ball d hd U (v n))
  obtain ⟨B, _, rfl⟩ := hm
  exact ⟨_, hx⟩

end SynchronousBinary.Tsirelson.Extend
