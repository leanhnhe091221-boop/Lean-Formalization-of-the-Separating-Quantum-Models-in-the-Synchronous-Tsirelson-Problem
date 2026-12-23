import SynchronousBinary.Six.Analysis.SixRationalTangent
import SynchronousBinary.Six.Geometry.SixHingeLaws

/-! An unconditional obstruction for precisely the one-sided tests in the last
section of the manuscript. The test is the positive part of a real affine
combination, not all words in the residues. Supremum transfer to these tests
from six projection rows is still a separate matter. -/
noncomputable section
namespace SynchronousBinary.Six
open MatrixAnalysis Filter
open scoped ComplexOrder CStarAlgebra
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- Raw scalar data that must be achieved by one competitor. The positive-part
tests are inequalities, not equalities, and only the curve squares are prescribed. -/
def PositivePartData (τ : A →ₗ[ℝ] ℝ) (σ : B →ₗ[ℝ] ℝ) (a b c : A) (a' b' c' : B) : Prop :=
  τ 1 = σ 1 ∧ τ a = σ a' ∧ τ b = σ b' ∧ τ c = σ c' ∧ ∀ t : ℝ, Regular t →
    τ ((rationalCurve a b c t)^2) = σ ((rationalCurve a' b' c' t)^2) ∧
    ∀ u v s : ℝ,
      τ (u • rationalCurve a b c t + v • rationalTangent a b c t - s • 1)⁺ ≤
      σ (u • rationalCurve a' b' c' t + v • rationalTangent a' b' c' t - s • 1)⁺

private theorem lin3_sa (x y z : A) (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) (hz : IsSelfAdjoint z)
    (u v s : ℝ) : IsSelfAdjoint (lin3 x y z u v s) :=
  (((IsSelfAdjoint.all u).smul hx).add ((IsSelfAdjoint.all v).smul hy)).add ((IsSelfAdjoint.all s).smul hz)

theorem PositivePartData.tangent {τ : A →ₗ[ℝ] ℝ} {σ : B →ₗ[ℝ] ℝ} {a b c : A} {a' b' c' : B}
    (d : PositivePartData τ σ a b c a' b' c') (ct : Continuous τ) (cs : Continuous σ)
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) (hc : IsSelfAdjoint c)
    (ha' : IsSelfAdjoint a') (hb' : IsSelfAdjoint b') (hc' : IsSelfAdjoint c') :
    RationalTangentData τ σ a b c a' b' c' := by
  obtain ⟨unit, ma, mb, mc, info⟩ := d
  intro t ht
  refine ⟨(info t ht).1, fun u v => ?_⟩
  let X := u • rationalCurve a b c t + v • rationalTangent a b c t
  let Y := u • rationalCurve a' b' c' t + v • rationalTangent a' b' c' t
  have hx : IsSelfAdjoint X := ((IsSelfAdjoint.all u).smul (lin3_sa _ _ _ ha hc hb _ _ _)).add
    ((IsSelfAdjoint.all v).smul (lin3_sa _ _ _ ha hc hb _ _ _))
  have hy : IsSelfAdjoint Y := ((IsSelfAdjoint.all u).smul (lin3_sa _ _ _ ha' hc' hb' _ _ _)).add
    ((IsSelfAdjoint.all v).smul (lin3_sa _ _ _ ha' hc' hb' _ _ _))
  have hxy : τ X = σ Y := by simp only [X, Y, rationalCurve, rationalTangent, lin3, map_add, map_smul, ma, mb, mc]
  apply HingeLawLE.convex (x := X) (y := Y) _ unit hxy hx hy ct cs
  intro s
  rw [cfc_hinge X hx, cfc_hinge Y hy]
  exact (info t ht).2 u v s

/-- No choice of matrix dimensions or one ultrafilter admits all these tests at
once for the obstructed triple. This theorem does not assume a six-question gap. -/
theorem exists_obstructed_positive_part_data : ∃ M : FiniteModel, ∃ a b c : M.algebra.toStarSubalgebra,
    0 ≤ a ∧ 0 ≤ b ∧ a*b = 0 ∧ (spectrum ℝ a).Finite ∧ (spectrum ℝ b).Finite ∧ IsStarProjection c ∧
    ∀ (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ atTop →
      ∀ x y z : MatrixFiniteOperatorAlgebra d hd U, 0 ≤ x → 0 ≤ y → IsStarProjection z →
      ¬ PositivePartData (realPartTrace M.trace.toLinearMap)
        (realPartTrace (matrixFinitePositiveTrace d hd U).toLinearMap) a b c x y z := by
  obtain ⟨M, a, b, c, ha, hb, hab, hsa, hsb, hc, obs⟩ := exists_obstructed_tangent_data
  refine ⟨M, a, b, c, ha, hb, hab, hsa, hsb, hc, fun d hd U hU x y z hx hy hz H => ?_⟩
  exact obs ⟨d, hd, U, hU, x, y, z, hx, hy, hz, H.tangent (Complex.continuous_re.comp (map_continuous M.trace))
    (Complex.continuous_re.comp (map_continuous (matrixFinitePositiveTrace d hd U))) ha.isSelfAdjoint
    hb.isSelfAdjoint hc.isSelfAdjoint hx.isSelfAdjoint hy.isSelfAdjoint hz.isSelfAdjoint⟩

end SynchronousBinary.Six
