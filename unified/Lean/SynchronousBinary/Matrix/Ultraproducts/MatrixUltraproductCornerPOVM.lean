import SynchronousBinary.Matrix.Projections.MatrixCornerPOVMApproximation

/-! Transport corner POVM approximation along a trace-preserving
star-isomorphism from the actual matrix quotient. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open Filter
open scoped Topology ComplexOrder

theorem matrixQuotient_equiv_corner_povm_moments {A I : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Fintype I] [Nonempty I]
    (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (τ : A →ₚ[ℂ] ℂ) (F : MatrixTracialQuotient dims (U : Filter ℕ) ≃⋆ₐ[ℂ] A)
    (hF : ∀ x, τ (F x)=matrixUltratrace dims hd U x)
    (E : A) (hE : IsStarProjection E) (hne : E≠0)
    (T : I → A) (hT : ∀ i, 0≤T i) (hs : ∑ i, T i=E) (hET : ∀ i, E*T i*E=T i) :
    MatrixPOVMApproximable (fun i j => (τ (T i*T j)).re/(τ E).re) := by
  let G := F.symm.trans (matrixFiniteEquiv dims hd U hU)
  have hG (a : A) : matrixFiniteTrace dims hd U (G a)=τ a := by
    change matrixFiniteTrace dims hd U (matrixFiniteEquiv dims hd U hU (F.symm a))=τ a
    rw [matrixFiniteEquiv_trace,← hF,F.apply_symm_apply]
  have hGE : G E≠0 := by
    intro h
    apply hne
    exact G.injective (h.trans (map_zero G).symm)
  have hGs : (∑ i, G (T i))=G E := by rw [← map_sum,hs]
  have hGT (i : I) : G E*G (T i)*G E=G (T i) := by rw [← map_mul,← map_mul,hET]
  have h := matrixFinite_corner_povm_moments_approximable dims hd U hU (G E)
    (hE.map G.toStarAlgHom) hGE (fun i => G (T i)) (fun i => map_nonneg G (hT i)) hGs hGT
  simpa only [← map_mul G,hG] using h

end SynchronousBinary.MatrixAnalysis
