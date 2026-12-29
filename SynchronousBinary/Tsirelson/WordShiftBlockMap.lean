import SynchronousBinary.Tsirelson.WordShiftOrbit
import SynchronousBinary.Tsirelson.PhysicalFrame
import SynchronousBinary.MatrixReindexStar

/-! Spectral coordinates in a full amplification of a coefficient algebra.
Both the scalar partial trace and the derivative are computed entrywise. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Shift
open Physical MatrixFrame
open scoped ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000

variable {I J A : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

def bigTrace (J : Type) [Fintype J] (τ : A →ₗ[ℝ] ℝ) : Big J A →ₗ[ℝ] ℝ where
  toFun X := (∑ i, τ (X i i)) / Fintype.card J
  map_add' x y := by simp only [CStarMatrix.add_apply,map_add,Finset.sum_add_distrib,add_div]
  map_smul' r x := by
    simp only [CStarMatrix.smul_apply,map_smul,smul_eq_mul,RingHom.id_apply,
      ← Finset.mul_sum,mul_div_assoc]

omit [DecidableEq J] [PartialOrder A] [StarOrderedRing A] in
theorem bigTrace_cyclic (τ : A →ₗ[ℝ] ℝ) (hc : ∀ x y, τ (x*y) = τ (y*x))
    (x y : Big J A) : bigTrace J τ (x*y) = bigTrace J τ (y*x) := by
  change (∑ i, τ ((x*y) i i)) / _ = (∑ i, τ ((y*x) i i)) / _
  simp only [CStarMatrix.mul_apply,map_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hc _ _

def relabel (o : Option I ≃ J) :
    Big J A ≃⋆ₐ[ℂ] Matrix (Option I) (Option I) A :=
  CStarMatrix.ofMatrixStarAlgEquiv.symm.trans (reindexStar o.symm)

omit [PartialOrder A] [StarOrderedRing A] in
lemma relabel_apply (o : Option I ≃ J) (x : Big J A) (i j) :
    relabel o x i j = x (o i) (o j) := rfl

def spectralBlocks (o : Option I ≃ J) (τ : A →ₗ[ℝ] ℝ) :
    Blocks (bigTrace J τ) τ 1 I where
  π := ((relabel (A:=A) o).toNonUnitalStarAlgHom).restrictScalars ℝ
  unit := by
    change relabel (A:=A) o 1 = _
    rw [map_one]
    rfl
  norm x i j := by
    change ‖x (o i) (o j)‖ ≤ ‖x‖
    exact CStarMatrix.norm_entry_le_norm
  trace x := by
    change ∑ i, τ (x (o i) (o i)) = _ * ((∑ j, τ (x j j)) / Fintype.card J)
    rw [o.sum_comp (fun i => τ (x i i)),dimension,← Fintype.card_congr o]
    exact (mul_div_cancel₀ _ (by positivity)).symm

theorem zero_iff [Nonempty J] (X : Big J A) :
    amplify Physical.E X = 0 ↔ (∑ i, X i i) = 0 := by
  have ht (φ : A →ₗ[ℂ] ℂ) : (slice φ X).trace = φ (∑ i, X i i) := by
    rw [map_sum]
    rfl
  constructor
  · intro h
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro φ
    have h₁ := congrArg (slice φ) h
    rw [slice_amplify,E_apply,map_zero,ht] at h₁
    obtain ⟨i⟩ := ‹Nonempty J›
    have h₂ := congrFun (congrFun h₁ i) i
    simpa [smul_eq_mul] using h₂
  · intro h
    apply slice_ext
    intro φ
    rw [slice_amplify,E_apply,ht,h,map_zero,zero_div,zero_smul,map_zero]

theorem centered_iff (o : Option I ≃ J) (τ : A →ₗ[ℝ] ℝ) (κ : ℝ) (P : Big J A) :
    amplify Physical.E (center (κ / Fintype.card J) P) = 0 ↔
      ∑ i, (spectralBlocks o τ).π P i i = κ • (1:A) := by
  have : Nonempty J := ⟨o none⟩
  rw [zero_iff]
  change _ ↔ ∑ i, P (o i) (o i) = _
  rw [o.sum_comp (fun i => P i i)]
  simp only [center,CStarMatrix.sub_apply,CStarMatrix.smul_apply,CStarMatrix.one_apply,
    if_true,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,sub_eq_zero,
    ← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_div_cancel₀ _ (by positivity : (Fintype.card J:ℝ) ≠ 0)]

def physicalKernel (o : Option I ≃ J) (L : Mat J →ₗ[ℂ] Mat J) : ShiftKernel (Option I) :=
  fun i j k l => 2 * (L (Matrix.single (o k) (o l) 1) (o j) (o i)).re

theorem amplified_kernel (o : Option I ≃ J) (τ : A →ₗ[ℝ] ℝ)
    (L : Mat J →ₗ[ℂ] Mat J) (h1 : L 1 = 0)
    (hr : ∀ i j k l, (L (Matrix.single k l 1) i j).im = 0)
    (ρ : ℝ) (P : Big J A) :
    (spectralBlocks o τ).π (amplify L (center ρ P)) =
      (1/2:ℝ) • response (physicalKernel o L) ((spectralBlocks o τ).π P) := by
  have hz : amplify L (1 : Big J A) = 0 := by
    rw [← tensor_one,amplify_tensor,h1]
    ext i j
    simp
  rw [center,map_sub,map_smul,hz,smul_zero,sub_zero]
  change (spectralBlocks o τ).π
    (∑ i, ∑ j, tensor (L (Matrix.single i j 1)) (P i j)) = _
  apply Matrix.ext
  intro i j
  simp only [map_sum,Matrix.sum_apply,Matrix.smul_apply,response,Finset.smul_sum]
  rw [← o.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← o.sum_comp]
  refine Finset.sum_congr rfl fun l _ => ?_

  change L (Matrix.single (o k) (o l) 1) (o i) (o j) • P (o k) (o l) =
    (1/2:ℝ) • (physicalKernel o L j i k l • P (o k) (o l))
  have he : L (Matrix.single (o k) (o l) 1) (o i) (o j) =
      (((1/2:ℝ) * physicalKernel o L j i k l) : ℂ) := by
    apply Complex.ext
    · simp [physicalKernel]
    · rw [hr]
      simp
  rw [he,← Complex.ofReal_mul,Complex.coe_smul,smul_smul]

end SynchronousBinary.Tsirelson.Word.Shift

