import SynchronousBinary.Tsirelson.BinarySpatial
import SynchronousBinary.OperatorSupportOrder

/-! Rounding on the original local space, in the state-vector norm.
The support of the positive part chooses zero at the tie. Either tie convention
gives the required factor two. The vector state is not assumed tracial. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 130000
namespace SynchronousBinary.Tsirelson.Binary
open GrowthAnalysis QuantumCorrelations CommutingStrategy
open scoped TensorProduct ComplexOrder InnerProductSpace
variable {ι : Type}
open OperatorSupport
open scoped CStarAlgebra
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

lemma cut_identity (X : H →L[ℂ] H) (hX : IsSelfAdjoint X) :
    ∃ P : H →L[ℂ] H, IsStarProjection P ∧
      P*X + X*P - P = (X+X-1)⁺ := by
  let Y := X+X-1
  let P := leftSupport Y⁺
  have hP : IsStarProjection P := leftSupport_isProjection _
  have hy : IsSelfAdjoint Y := (hX.add hX).sub (IsSelfAdjoint.one _)
  have hpos := (CFC.posPart_nonneg Y).isSelfAdjoint
  have hz : P * Y⁻ = 0 := by
    have h := leftSupport_orthogonal _ _ hpos (CFC.posPart_mul_negPart Y)
    rw [← leftSupport_mul Y⁻,← mul_assoc,show P * leftSupport Y⁻ = 0 from h,zero_mul]
  have h₁ : P*Y = Y⁺ := by
    calc
      _ = P * (Y⁺ - Y⁻) := by rw [CFC.posPart_sub_negPart Y hy]
      _ = _ := by rw [mul_sub,hz,sub_zero]; exact leftSupport_mul _
  have h₂ : Y*P = Y⁺ := by
    simpa only [star_mul,hP.isSelfAdjoint.star_eq,hy.star_eq,hpos.star_eq] using congrArg star h₁
  refine ⟨P,hP,?_⟩
  change P*X + X*P - P = Y⁺
  apply smul_right_injective _ (show (2:ℝ) ≠ 0 by norm_num)
  dsimp only
  rw [two_smul,two_smul,← h₁,show P*Y + P*Y = P*Y + Y*P by rw [h₁,h₂]]
  simp only [Y,mul_sub,sub_mul,mul_add,add_mul,one_mul,mul_one]
  abel

lemma state_square (x : K) (A : K →L[ℂ] K) (h : IsSelfAdjoint A) :
    (vectorState x (A*A)).re = ‖A x‖^2 := by
  have he : inner ℂ x (A (A x)) = inner ℂ (A x) (A x) := by
    have e := A.adjoint_inner_right x (A x)
    change inner ℂ x (star A (A x)) = _ at e
    rwa [h.star_eq] at e
  exact (congrArg Complex.re he).trans (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

lemma map_positive (φ : (H →L[ℂ] H) →⋆ₐ[ℂ] (K →L[ℂ] K)) (A : H →L[ℂ] H)
    (ha : 0 ≤ A) : 0 ≤ φ A := by
  have h := star_mul_self_nonneg (φ (CFC.sqrt A))
  rwa [← map_star,← map_mul,(CFC.sqrt_nonneg A).isSelfAdjoint.star_eq,
    CFC.sqrt_mul_sqrt_self _ ha] at h

/-- The cut minimizes squared distance in this vector state among the indicated
remote projections. The resulting local and remote projections are within twice
the original error, even on infinite-dimensional Hilbert spaces. -/
theorem round_against (φ : (H →L[ℂ] H) →⋆ₐ[ℂ] (K →L[ℂ] K))
    (X : H →L[ℂ] H) (hX : IsSelfAdjoint X) (B : K →L[ℂ] K)
    (hb : IsStarProjection B) (hc : ∀ T, Commute B (φ T)) (ξ : K) :
    ∃ P : H →L[ℂ] H, IsStarProjection P ∧ ‖φ P ξ - B ξ‖ ≤ 2 * ‖φ X ξ - B ξ‖ := by
  obtain ⟨P,hP,he⟩ := cut_identity X hX
  let Y := X+X-1
  have hY : IsSelfAdjoint Y := (hX.add hX).sub (IsSelfAdjoint.one _)
  have hpos : B * φ Y ≤ φ Y⁺ := by
    have h₁ := ((Commute.one_left _).sub_left (hc Y⁺)).mul_nonneg
      hb.one_sub.nonneg (map_positive φ _ (CFC.posPart_nonneg Y))
    have h₂ := (hc Y⁻).mul_nonneg hb.nonneg (map_positive φ _ (CFC.negPart_nonneg Y))
    apply sub_nonneg.mp
    convert add_nonneg h₁ h₂ using 1
    rw [sub_mul,one_mul]
    calc
      _ = φ Y⁺ - B * φ (Y⁺ - Y⁻) := by rw [CFC.posPart_sub_negPart Y hY]
      _ = _ := by rw [map_sub,mul_sub]; abel
  have he' : φ P * φ X + φ X * φ P - φ P = φ Y⁺ := by
    rw [← map_mul,← map_mul,← map_add,← map_sub,he]
  have hx : (φ X-φ P)*(φ X-φ P) ≤ (φ X-B)*(φ X-B) := by
    rw [← he'] at hpos
    simp only [Y,map_sub,map_add,map_one,mul_sub,mul_add,mul_one] at hpos
    simp only [mul_sub,sub_mul,(hP.map φ).isIdempotentElem.eq,hb.isIdempotentElem.eq,
      ← (hc X).eq]
    exact (show φ X * φ X - φ P * φ X - (φ X * φ P - φ P) =
        φ X * φ X - (φ P * φ X + φ X * φ P - φ P) by abel).trans_le
      ((sub_le_sub_left hpos _).trans_eq (by abel))
  have hq : (vectorState ξ ((φ X-φ P)*(φ X-φ P))).re ≤
      (vectorState ξ ((φ X-B)*(φ X-B))).re :=
    (Complex.le_def.mp ((vectorState ξ).monotone hx)).1
  rw [state_square ξ _ ((hX.map φ).sub (hP.map φ).isSelfAdjoint),
    state_square ξ _ ((hX.map φ).sub hb.isSelfAdjoint),
    sub_apply,sub_apply] at hq
  have hn : ‖φ X ξ - φ P ξ‖ ≤ ‖φ X ξ - B ξ‖ :=
    le_of_sq_le_sq hq (norm_nonneg _)
  refine ⟨P,hP,?_⟩
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub (φ P ξ) (φ X ξ) (B ξ)).trans
    (add_le_add ((norm_sub_rev _ _).trans_le hn) le_rfl)

end SynchronousBinary.Tsirelson.Binary
