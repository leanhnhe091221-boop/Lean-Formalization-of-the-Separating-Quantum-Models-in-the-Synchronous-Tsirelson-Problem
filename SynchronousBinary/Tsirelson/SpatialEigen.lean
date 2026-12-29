import SynchronousBinary.Tsirelson.SpatialSlices
import SynchronousBinary.Tsirelson.NonclosureFinite

/-! Synchrony preserves each eigenspace of the reduced density operator.
Any scalar sum visible on the state therefore holds on a nonzero finite
eigenspace, where an ordinary rank computation rules out an irrational scalar. -/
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
namespace Slices
open Module Module.End UniformSpace
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

lemma move {P : H →L[ℂ] H} (hp : IsSelfAdjoint P) (x y : H) :
    inner ℂ (P x) y = inner ℂ x (P y) := by
  rw [← P.adjoint_inner_right,hp.adjoint_eq]

lemma alice_slice (ξ : Joint H K) {P : H →L[ℂ] H} (hp : IsSelfAdjoint P) (x : H) (y : K) :
    slice ξ (P x) y = slice (onA K P ξ) x y := by
  rw [apply_slice,apply_slice,move (hp.map (onA K))]
  change _ = inner ℂ ξ (completedSpatial P 1 ((x ⊗ₜ[ℂ] y : H ⊗[ℂ] K) : Joint H K))
  rw [completedSpatial_coe,TensorProduct.mapL_tmul,one_apply_eq_self]

lemma bob_slice (ξ : Joint H K) {P : K →L[ℂ] K} (hp : IsSelfAdjoint P) (x : H) (y : K) :
    slice ξ x (P y) = slice (onB H P ξ) x y := by
  rw [apply_slice,apply_slice,move (hp.map (onB H))]
  change _ = inner ℂ ξ (completedSpatial 1 P ((x ⊗ₜ[ℂ] y : H ⊗[ℂ] K) : Joint H K))
  rw [completedSpatial_coe,TensorProduct.mapL_tmul,one_apply_eq_self]

theorem density_commutes (ξ : Joint H K) {P : H →L[ℂ] H} {R : K →L[ℂ] K}
    (hp : IsSelfAdjoint P) (hr : IsSelfAdjoint R) (he : onA K P ξ = onB H R ξ) :
    Commute (density ξ) P := by
  have h (x : H) (y : K) : slice ξ (P x) y = slice ξ x (R y) := by
    rw [alice_slice _ hp,bob_slice _ hr,he]
  have ht (x) : right ξ (P x) = R (right ξ x) := by
    apply ext_inner_right ℂ
    intro y
    rw [right_inner,move hr,right_inner,h]
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  change inner ℂ (density ξ (P x)) y = inner ℂ (P (density ξ x)) y
  rw [move hp,density_inner,density_inner,ht,ht,move hr]

theorem annihilate (ξ : Joint H K) {P : H →L[ℂ] H}
    (hp : IsSelfAdjoint P) (he : onA K P ξ = 0) (x : H) : P (density ξ x) = 0 := by
  apply ext_inner_right ℂ
  intro y
  rw [move hp,inner_zero_left]
  change inner ℂ (left ξ (right ξ x)) (P y) = _
  rw [left_inner,alice_slice _ hp,he,apply_slice,inner_zero_left]

theorem finite_sector {ξ : Joint H K} (hx : ‖ξ‖ = 1) :
    ∃ μ : ℂ, μ ≠ 0 ∧ Nontrivial (eigenspace (density ξ).toLinearMap μ) ∧
      FiniteDimensional ℂ (eigenspace (density ξ).toLinearMap μ) := by
  have hc := compact_density ξ
  have he := mt (ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hc
    (symmetric_density ξ)).mp (density_ne hx)
  push Not at he
  obtain ⟨μ,hm,h0⟩ := he
  obtain ⟨x,h⟩ := hm.exists_hasEigenvector
  exact ⟨μ,h0,⟨⟨⟨x,h.1⟩,0,fun hz => h.2 (congrArg Subtype.val hz)⟩⟩,
    ContinuousLinearMap.finite_dimensional_eigenspace hc μ h0⟩

theorem no_irrational [Fintype ι] (P : ι → H →L[ℂ] H) (R : ι → K →L[ℂ] K)
    (hp : ∀ i, IsStarProjection (P i)) (hr : ∀ i, IsStarProjection (R i))
    {ξ : Joint H K} (hx : ‖ξ‖ = 1) (hs : ∀ i, onA K (P i) ξ = onB H (R i) ξ)
    {a : ℝ} (ha : Irrational a)
    (he : onA K ((∑ i, P i) - a • 1) ξ = 0) : False := by
  obtain ⟨μ,h0,hn,hf⟩ := finite_sector hx
  let V := eigenspace (density ξ).toLinearMap μ
  have inv (i) (x : H) (hx' : x ∈ V) : P i x ∈ V := by
    have hc := density_commutes ξ (hp i).isSelfAdjoint (hr i).isSelfAdjoint (hs i)
    have e : density ξ x = μ • x := mem_eigenspace_iff.mp hx'
    apply mem_eigenspace_iff.mpr
    change (density ξ * P i) x = μ • P i x
    rw [hc.eq]
    change P i (density ξ x) = _
    rw [e,map_smul]
  let Q (i) : Module.End ℂ V := (P i).toLinearMap.restrict (inv i)
  have hq (i) : IsIdempotentElem (Q i) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (P i * P i) x.val = P i x.val
    rw [(hp i).isIdempotentElem.eq]
  have sa : IsSelfAdjoint ((∑ i, P i) - a • 1) := by
    simp only [IsSelfAdjoint,star_sub,star_sum,star_smul,star_trivial,star_one,
      fun i => (hp i).isSelfAdjoint.star_eq]
  apply no_irrational_sum_of_idempotents Q hq ha
  apply LinearMap.ext
  intro x
  have e : density ξ x.val = μ • x.val := mem_eigenspace_iff.mp x.property
  have hz := annihilate ξ sa he x.val
  rw [e,map_smul,smul_eq_zero] at hz
  have hb := sub_eq_zero.mp (show (∑ i, P i) x.val - (a • (1 : H →L[ℂ] H)) x.val = 0
    from hz.resolve_left h0)
  apply Subtype.ext
  simp only [LinearMap.sum_apply,Submodule.coe_sum,Q,LinearMap.restrict_apply,
    ContinuousLinearMap.coe_coe,LinearMap.smul_apply,Module.End.one_apply,Submodule.coe_smul_of_tower,
    Complex.coe_smul]
  simpa only [_root_.sum_apply,smul_apply,one_apply_eq_self] using hb

end Slices
end SynchronousBinary.Tsirelson.Binary
