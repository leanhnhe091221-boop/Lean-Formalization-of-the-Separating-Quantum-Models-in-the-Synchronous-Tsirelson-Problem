import SynchronousBinary.Tsirelson.AffineSamples
import SynchronousBinary.Tsirelson.AffineRounding

/-! Solve the real relation for one missing projection. All available
measurements are fixed, and the estimate holds on the given state vector. -/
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
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

lemma projected {P : K →L[ℂ] K} (hp : IsStarProjection P) {x : K} (hx : ‖x‖ = 1) :
    ‖P x‖ ≤ 1 ∧ dot (P x) (P x) = dot x (P x) := by
  constructor
  · exact (P.le_opNorm x).trans (by rw [hx,mul_one]; exact hp.norm_le)
  · rw [dot_self,dot_symm]
    exact projection_norm_sq _ (ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection.mp hp) _

omit [CompleteSpace H] in
lemma sample_perturbation {x y z w : H} {α β ε t : ℝ}
    (hx : ‖x-z‖ ≤ α) (hy : ‖y-w‖ ≤ β) (hz : ‖z‖ ≤ 1) (hy' : ‖y‖ ≤ 1)
    (h : |dot z w - t| ≤ ε) : |dot x y - t| ≤ ε + (α + β) := by
  rw [add_comm α β,← add_assoc]
  refine dot_change hx hy' ?_
  rw [dot_symm]
  exact dot_change hy hz (by rwa [dot_symm])

lemma real_apply (φ : (H →L[ℂ] H) →⋆ₐ[ℂ] (K →L[ℂ] K))
    (r : ℝ) (X : H →L[ℂ] H) (x : K) : φ (r • X) x = r • φ X x := by
  rw [← Complex.coe_smul,map_smul,smul_apply,Complex.coe_smul]

variable [Fintype ι]

def sideError (c₀ : ℝ) (c : ι → ℝ) (i : ι) (ε : ℝ) :=
  2 * (|c₀| + ∑ j, |c j|) * |c i|⁻¹ * Real.sqrt (gramError ε)

lemma side_nonneg (c₀ : ℝ) (c : ι → ℝ) (i : ι) (ε : ℝ) : 0 ≤ sideError c₀ c i ε := by
  unfold sideError
  positivity

theorem repair_side {m : Moments ι} (r : NormalTracialRealization m)
    (c₀ : ℝ) (c : ι → ℝ)
    (hrel : c₀ • (1 : r.algebra.toStarSubalgebra) + ∑ i, c i • r.projections i = 0)
    (a b : ι) (hba : b ≠ a) (hb : c b ≠ 0)
    (φ : (H →L[ℂ] H) →⋆ₐ[ℂ] (K →L[ℂ] K)) (P : ι → H →L[ℂ] H) (B : ι → K →L[ℂ] K)
    (hp : ∀ i, IsStarProjection (P i)) (hB : IsStarProjection (B b))
    (comm : ∀ X, Commute (B b) (φ X)) (x : K) (hx : ‖x‖ = 1) {ε : ℝ}
    (h : Samples m x (fun i => φ (P i) x) (fun i => B i x) a b ε) :
    ∃ A : ι → H →L[ℂ] H, (∀ i, IsStarProjection (A i)) ∧ (∀ i, i ≠ b → A i = P i) ∧
      ∀ i, ∃ z, Available (fun j => φ (P j) x) (fun j => B j x) a b i z ∧
        ‖φ (A i) x - z‖ ≤ sideError c₀ c b ε := by
  classical
  let z (i : ι) := if i = b then B b x else φ (P i) x
  have hz (i) : Available (fun j => φ (P j) x) (fun j => B j x) a b i (z i) := by
    by_cases hi : i = b
    · subst i; exact .inr ⟨hba,if_pos rfl⟩
    exact .inl ⟨hi,if_neg hi⟩
  have hr := h.residual r c₀ c hrel hx z hz
  let Y := c₀ • (1 : H →L[ℂ] H) + ∑ i ∈ Finset.univ.erase b, c i • P i
  let X := (-(c b)⁻¹) • Y
  have hY : IsSelfAdjoint Y := by
    simp only [Y,IsSelfAdjoint,star_add,star_smul,star_trivial,star_one,star_sum,
      fun i => (hp i).isSelfAdjoint.star_eq]
  have he : φ Y x + c b • B b x = c₀ • x + ∑ i, c i • z i := by
    have hl : (∑ i ∈ Finset.univ.erase b, c i • z i) =
        ∑ i ∈ Finset.univ.erase b, c i • φ (P i) x :=
      Finset.sum_congr rfl fun i hi => by rw [show z i = _ from if_neg (Finset.mem_erase.mp hi).1]
    rw [← Finset.sum_erase_add _ (fun i => c i • z i) (Finset.mem_univ b),hl,
      show z b = B b x from if_pos rfl,← add_assoc]
    simp only [Y,map_add,map_sum,_root_.sum_apply,add_apply,real_apply,map_one,
      one_apply_eq_self]
  have hs : IsSelfAdjoint X := (IsSelfAdjoint.all _).smul hY
  obtain ⟨R,hR,hd⟩ := round_against φ X hs _ hB comm x
  have hv : ‖φ R x - B b x‖ ≤ sideError c₀ c b ε := by
    have ht : φ X x - B b x = (-(c b)⁻¹) • (φ Y x + c b • B b x) := by
      rw [show φ X x = _ from real_apply φ _ Y x,smul_add,neg_smul,neg_smul,
        inv_smul_smul₀ hb,sub_eq_add_neg]
    rw [ht,he,norm_smul,Real.norm_eq_abs,abs_neg,abs_inv] at hd
    refine hd.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr
      (by positivity : 0 ≤ |c b|⁻¹)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
    unfold sideError
    ring
  refine ⟨Function.update P b R,?_,fun i hi => Function.update_of_ne hi _ _,?_⟩
  · intro i
    by_cases hi : i = b
    · subst i; simpa using hR
    simpa [hi] using hp i
  · intro i
    refine ⟨z i,hz i,?_⟩
    by_cases hi : i = b
    · subst i; simpa [z] using hv
    simpa [hi,z] using side_nonneg c₀ c b ε

end SynchronousBinary.Tsirelson.Binary
