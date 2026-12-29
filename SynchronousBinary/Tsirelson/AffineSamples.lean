import SynchronousBinary.Tsirelson.AffineGram

/-! Gram estimates for all choices of an available vector at each label.
For two distinct labels on the same side, only one shared label has to switch. -/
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
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure Samples (m : Moments ι) (x : H) (A B : ι → H) (u v : ι) (ε : ℝ) : Prop where
  nonneg : 0 ≤ ε
  symm : ∀ i j, m i j = m j i
  left : ∀ i, i ≠ v → ‖A i‖ ≤ 1 ∧ dot (A i) (A i) = dot x (A i) ∧
    |dot x (A i) - m i i| ≤ ε
  right : ∀ j, j ≠ u → ‖B j‖ ≤ 1 ∧ dot (B j) (B j) = dot x (B j) ∧
    |dot x (B j) - m j j| ≤ ε
  cross : ∀ i j, i ≠ v → j ≠ u → |dot (A i) (B j) - m i j| ≤ ε

def Available (A B : ι → H) (u v i : ι) (z : H) : Prop :=
  (i ≠ v ∧ z = A i) ∨ (i ≠ u ∧ z = B i)

variable {m : Moments ι} {x : H} {A B : ι → H} {a b i j : ι} {ε : ℝ}

lemma gram_ge (ε : ℝ) : ε ≤ gramError ε := le_add_of_nonneg_right (by positivity)

namespace Samples
variable (h : Samples m x A B a b ε)
include h

lemma flip : Samples m x B A b a ε where
  nonneg := h.nonneg
  symm := h.symm
  left := h.right
  right := h.left
  cross i j hi hj := by rw [dot_symm,h.symm]; exact h.cross _ _ hj hi

lemma shared (hi : i ≠ b) (hi' : i ≠ a) : ‖A i - B i‖ ≤ 2*Real.sqrt ε := by
  have h₁ := h.left i hi
  have h₂ := h.right i hi'
  have h₃ := h.cross i i hi hi'
  have he : ‖A i-B i‖^2 = dot (A i) (A i) + dot (B i) (B i) - 2*dot (A i) (B i) := by
    rw [dot_self,dot_self]
    rw [norm_sub_sq (𝕜 := ℂ),RCLike.re_eq_complex_re,dot]
    ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [he,h₁.2.1,h₂.2.1,mul_pow,Real.sq_sqrt h.nonneg]
  linarith only [(abs_le.mp h₁.2.2).2,(abs_le.mp h₂.2.2).2,(abs_le.mp h₃).1]

lemma same_left (hi : i ≠ b) (hj : j ≠ b) :
    |dot (A i) (A j) - m i j| ≤ gramError ε := by
  by_cases he : i = j
  · subst j
    rw [(h.left i hi).2.1]
    exact (h.left i hi).2.2.trans (gram_ge _)
  by_cases ha : i = a
  · have hj' : j ≠ a := fun e => he (ha.trans e.symm)
    rw [dot_symm]
    exact dot_change (h.shared hj hj') (h.left i hi).1 (by
      rw [dot_symm]; exact h.cross _ _ hi hj')
  exact dot_change (h.shared hi ha) (h.left j hj).1 (h.flip.cross _ _ ha hj)

lemma norm {z : H} (hz : Available A B a b i z) : ‖z‖ ≤ 1 := by
  rcases hz with ⟨hi,rfl⟩ | ⟨hi,rfl⟩
  · exact (h.left i hi).1
  · exact (h.right i hi).1

lemma marginal {z : H} (hz : Available A B a b i z) :
    |dot x z - m i i| ≤ gramError ε := by
  rcases hz with ⟨hi,rfl⟩ | ⟨hi,rfl⟩
  · exact (h.left i hi).2.2.trans (gram_ge _)
  · exact (h.right i hi).2.2.trans (gram_ge _)

lemma gram {z w : H} (hz : Available A B a b i z) (hw : Available A B a b j w) :
    |dot z w - m i j| ≤ gramError ε := by
  rcases hz with ⟨hi,rfl⟩ | ⟨hi,rfl⟩ <;> rcases hw with ⟨hj,rfl⟩ | ⟨hj,rfl⟩
  · exact h.same_left hi hj
  · exact (h.cross _ _ hi hj).trans (gram_ge _)
  · exact (h.flip.cross _ _ hi hj).trans (gram_ge _)
  · exact h.flip.same_left hi hj

lemma residual [Fintype ι] (r : NormalTracialRealization m)
    (c₀ : ℝ) (c : ι → ℝ) (hrel : c₀ • (1 : r.algebra.toStarSubalgebra) +
      ∑ i, c i • r.projections i = 0) (hx : ‖x‖ = 1) (z : ι → H)
    (hz : ∀ i, Available A B a b i (z i)) :
    ‖c₀ • x + ∑ i, c i • z i‖ ≤
      (|c₀| + ∑ i, |c i|) * Real.sqrt (gramError ε) :=
  affine_residual r c₀ c hrel x hx z (h.nonneg.trans (gram_ge _))
    (fun i => h.marginal (hz i)) (fun i j => h.gram (hz i) (hz j))

end Samples

end SynchronousBinary.Tsirelson.Binary
