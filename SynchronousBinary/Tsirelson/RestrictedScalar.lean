import SynchronousBinary.Tsirelson.RestrictedMaps
import SynchronousBinary.MatrixUltraproductDiffuse

/-! The scalar matrices give a trace-preserving inclusion of each matrix
limit in the corresponding restricted ultraproduct. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Restricted
open Filter MatrixAnalysis MatrixSpectral
open scoped ComplexOrder Topology MatrixOrder Matrix.Norms.L2Operator
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 170000

variable (X : Space) (k : ℕ) (hk : 0 < k)

def scalarMap : CMatrix k →⋆ₐ[ℂ] (X.amp k hk).Alg :=
  (X.matrixEquiv k hk).toStarAlgHom.comp scalarEmbedding

theorem scalarMap_trace (a : CMatrix k) : (X.amp k hk).tr (scalarMap X k hk a) =
    normalizedTrace a := by
  change (X.amp k hk).tr (X.matrixEquiv k hk (scalarEmbedding a)) = _
  rw [Space.matrix_trace]
  simp only [scalarEmbedding_apply, map_smul,X.one,smul_eq_mul,mul_one]
  rfl

variable (d : ℕ → ℕ) (hd : ∀ i, 0 < d i) (U : Ultrafilter ℕ)

def scalarSections :
    BoundedMatrixSequence d →⋆ₐ[ℂ] Sections (fun i => X.amp (d i) (hd i)) where
  toFun a := bounded _ (fun i => scalarMap X _ (hd i) (a.val i))
    (BoundedMatrixSequence.bound d a).choose (fun i =>
      (NonUnitalStarAlgHom.norm_apply_le (scalarMap X _ (hd i)) _).trans
        ((BoundedMatrixSequence.bound d a).choose_spec.2 i))
  map_zero' := ext _ _ _ (fun i => map_zero (scalarMap X _ (hd i)))
  map_one' := ext _ _ _ (fun i => map_one (scalarMap X _ (hd i)))
  map_add' a b := ext _ _ _ (fun i => map_add (scalarMap X _ (hd i)) (a.val i) (b.val i))
  map_mul' a b := ext _ _ _ (fun i => map_mul (scalarMap X _ (hd i)) (a.val i) (b.val i))
  map_star' a := ext _ _ _ (fun i => map_star (scalarMap X _ (hd i)) (a.val i))
  commutes' z := ext _ _ _ (fun i => (scalarMap X _ (hd i)).commutes z)

def matrixLimit : Space.{0} where
  H := MatrixTraceHilbert d hd U
  M := matrixVonNeumannAlgebra d hd U
  tr := matrixFinitePositiveTrace d hd U
  one := matrixFiniteTrace_one d hd U
  cyc := matrixFiniteTrace_mul_comm d hd U

theorem scalar_limit (hU : (U : Filter ℕ) ≤ atTop) :
    Maps (matrixLimit d hd U) (product (fun i => X.amp (d i) (hd i)) U) := by
  let E := matrixFiniteEquiv d hd U hU
  let f := E.toStarAlgHom.comp (matrixQuotientStarAlgHom d (U : Filter ℕ))
  apply Maps.descend f ((mk _ U).comp (scalarSections X d hd))
    (E.surjective.comp (matrixQuotientMk_surjective d (U : Filter ℕ))) (faithful _ _)
  intro a
  change _ = matrixFiniteTrace d hd U (matrixFiniteEquiv d hd U hU
    (matrixQuotientMk d (U : Filter ℕ) a))
  rw [matrixFiniteEquiv_trace,matrixUltratrace_mk]
  exact tendsto_nhds_unique (trace_tendsto _ U (scalarSections X d hd a))
    ((matrixSequenceUltratrace_tendsto d hd U a).congr (fun i =>
      (scalarMap_trace X _ (hd i) (a.val i)).symm))

theorem scalar_embedding (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ F : MatrixTracialQuotient d (U : Filter ℕ) →⋆ₐ[ℂ]
        (product (fun i => X.amp (d i) (hd i)) U).Alg,
      Function.Injective F ∧ ∀ x, (product (fun i => X.amp (d i) (hd i)) U).tr (F x) =
        matrixUltratrace d hd U x := by
  obtain ⟨f,hf⟩ := scalar_limit X d hd U hU
  let F := f.comp (matrixFiniteEquiv d hd U hU).toStarAlgHom
  have ht (x) : (product (fun i => X.amp (d i) (hd i)) U).tr (F x) =
      matrixUltratrace d hd U x := (hf _).trans (matrixFiniteEquiv_trace d hd U hU x)
  refine ⟨F,?_,ht⟩
  intro a b h
  apply sub_eq_zero.mp
  apply (matrixUltratrace_faithful d hd U _).mp
  rw [← ht,map_mul F,map_sub,h,sub_self,mul_zero,map_zero]

end SynchronousBinary.Tsirelson.Restricted
