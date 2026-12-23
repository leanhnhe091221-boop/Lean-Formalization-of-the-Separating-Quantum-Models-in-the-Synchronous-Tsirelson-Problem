import SynchronousBinary.Four.Exact.Relabel
import SynchronousBinary.Four.Approximation.FourObjectiveDefinitions
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Orthogonal blocks and normalized traces

We split off a common invariant subspace and its orthogonal complement.
The weighted sum formula below permits a minimal-dimension choice instead
of an explicit enumeration of irreducible blocks.
-/
noncomputable section
namespace SynchronousBinary.FourExact
open Module LinearMap FourGraded
open scoped InnerProductSpace

abbrev Moment := Moments (Fin 4)
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev Space (d : ℕ) := EuclideanSpace ℂ (Fin d)

/-- Realization in one prescribed full matrix algebra, with its normalized trace. -/
def RealizedAt (d : ℕ) (m : Moment) : Prop :=
  ∃ P : Fin 4 → Mat d, (∀ i, IsStarProjection (P i)) ∧ m = matrixMoments P

lemma RealizedAt.matrix {d : ℕ} {m : Moment} (h : RealizedAt d m) (hd : 0 < d) :
    MatrixRealizable m := by
  obtain ⟨P,hp,he⟩ := h
  exact ⟨d,hd,P,fun i => ⟨(hp i).isIdempotentElem, (hp i).isSelfAdjoint⟩,he⟩

lemma matrix_iff_realizedAt (m : Moment) : MatrixRealizable m ↔ ∃ d, 0 < d ∧ RealizedAt d m := by
  constructor
  · rintro ⟨d,hd,P,hp,he⟩
    exact ⟨d,hd,P,fun i => ⟨(hp i).1,(hp i).2⟩,he⟩
  · rintro ⟨d,hd,hr⟩
    exact hr.matrix hd

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

def operatorMoments (P : Fin 4 → End ℂ H) : Moment :=
  fun i j => (LinearMap.trace ℂ H (P i * P j)).re / dimC H

lemma operatorMoments_matrix (P : Fin 4 → End ℂ H) (hp : ∀ i, IsStarProjection (P i)) :
    RealizedAt (finrank ℂ H) (operatorMoments P) := by
  let B := stdOrthonormalBasis ℂ H
  let e := LinearMap.toMatrixOrthonormal B
  refine ⟨fun i => e (P i), fun i => (hp i).map e, ?_⟩
  funext i j
  unfold operatorMoments matrixMoments
  rw [← map_mul, LinearMap.trace_eq_matrix_trace ℂ B.toBasis]
  rfl

def matrixOperator {d : ℕ} : Mat d ≃⋆ₐ[ℂ] End ℂ (Space d) :=
  (LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Fin d) ℂ)).symm

lemma dimC_space (d : ℕ) : dimC (Space d) = d := by simp [dimC, Space]

lemma matrixOperator_moments {d : ℕ} (P : Fin 4 → Mat d) :
    operatorMoments (matrixOperator ∘ P) = matrixMoments P := by
  funext i j
  simp only [operatorMoments, Function.comp_apply, ← map_mul, dimC_space, matrixMoments]
  exact congrArg (fun z : ℂ => z.re / d) (Matrix.trace_toLin_eq (P i * P j)
    (EuclideanSpace.basisFun (Fin d) ℂ).toBasis)

variable {P : Fin 4 → End ℂ H} {Y : Submodule ℂ H}

lemma Invariant.orthogonal (hy : Invariant P Y) (hp : ∀ i, IsStarProjection (P i)) :
    Invariant P Yᗮ := by
  intro i x hx
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro y h
  have he := (LinearMap.isSymmetric_iff_isSelfAdjoint _).mpr (hp i).isSelfAdjoint
  rw [← he y x]
  exact hx _ (hy i y h)

def block (hy : Invariant P Y) : Fin 4 → End ℂ Y :=
  fun i => (P i).restrict (hy i)

lemma block_projection (hy : Invariant P Y) (hp : ∀ i, IsStarProjection (P i)) :
    ∀ i, IsStarProjection (block hy i) := by
  intro i
  constructor
  · apply LinearMap.ext
    intro x
    exact Subtype.ext (LinearMap.congr_fun (hp i).isIdempotentElem.eq x.val)
  · apply (LinearMap.isSymmetric_iff_isSelfAdjoint _).mp
    exact ((LinearMap.isSymmetric_iff_isSelfAdjoint _).mpr
      (hp i).isSelfAdjoint).restrict_invariant (hy i)

lemma block_trace (hy : Invariant P Y) (i j : Fin 4) :
    LinearMap.trace ℂ Y (block hy i * block hy j) =
      LinearMap.trace ℂ H (Y.starProjection.toLinearMap * (P i * P j)) := by
  let f := Y.subtype
  let g := Y.orthogonalProjectionOnto.toLinearMap.comp (P i * P j)
  have he : block hy i * block hy j = g.comp f := by
    apply LinearMap.ext
    intro x
    exact (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (block hy i (block hy j x))).symm
  rw [he]
  exact LinearMap.trace_comp_comm' f g

lemma split_trace (hy : Invariant P Y) (ho : Invariant P Yᗮ) (i j : Fin 4) :
    LinearMap.trace ℂ Y (block hy i * block hy j) +
      LinearMap.trace ℂ Yᗮ (block ho i * block ho j) =
      LinearMap.trace ℂ H (P i * P j) := by
  have he : Y.starProjection.toLinearMap + Yᗮ.starProjection.toLinearMap = (1 : End ℂ H) :=
    LinearMap.ext fun x => Submodule.starProjection_add_starProjection_orthogonal x
  rw [block_trace, block_trace, ← map_add, ← add_mul, he, one_mul]

lemma dimC_add_orthogonal (Y : Submodule ℂ H) : dimC Y + dimC Yᗮ = dimC H := by
  unfold dimC
  exact_mod_cast Y.finrank_add_finrank_orthogonal

lemma split_moments (hy : Invariant P Y) (ho : Invariant P Yᗮ)
    (h₀ : 0 < dimC Y) (h₁ : 0 < dimC Yᗮ) :
    dimC Y • operatorMoments (block hy) + dimC Yᗮ • operatorMoments (block ho) =
      dimC H • operatorMoments P := by
  have hh : 0 < dimC H := (dimC_add_orthogonal Y) ▸ add_pos h₀ h₁
  funext i j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, operatorMoments,
    mul_div_cancel₀ _ h₀.ne', mul_div_cancel₀ _ h₁.ne', mul_div_cancel₀ _ hh.ne']
  exact congrArg Complex.re (split_trace hy ho i j)

/-- If every smaller model has strictly smaller value, the tuple cannot
split into two nonzero blocks: their weighted mean is the given value. -/
theorem irreducible_of_minimal_dimension (hp : ∀ i, IsStarProjection (P i))
    (f : Moment →ₗ[ℝ] ℝ)
    (hmin : ∀ n : ℕ, 0 < n → n < finrank ℂ H → ∀ m, RealizedAt n m →
      f m < f (operatorMoments P)) : Irreducible P := by
  intro Y hy
  by_cases h₀ : Y = ⊥
  · exact Or.inl h₀
  right
  by_contra h₁
  have ho := hy.orthogonal hp
  have ha := dimC_pos h₀
  have hb : 0 < dimC Yᗮ := by linarith [dimC_lt h₁, dimC_add_orthogonal Y]
  have ltblock (Z : Submodule ℂ H) (hz : Invariant P Z) (hz₀ : 0 < dimC Z)
      (hz₁ : dimC Z < dimC H) :
      dimC Z * f (operatorMoments (block hz)) < dimC Z * f (operatorMoments P) := by
    apply mul_lt_mul_of_pos_left _ hz₀
    unfold dimC at hz₀ hz₁
    exact hmin _ (by exact_mod_cast hz₀) (by exact_mod_cast hz₁) _
      (operatorMoments_matrix _ (block_projection hz hp))
  have hh := add_lt_add (ltblock Y hy ha (dimC_lt h₁))
    (ltblock Yᗮ ho hb (by linarith [dimC_add_orthogonal Y]))
  have he := congrArg f (split_moments hy ho ha hb)
  simp only [map_add, map_smul, smul_eq_mul] at he
  rw [← add_mul, dimC_add_orthogonal Y, he] at hh
  exact lt_irrefl _ hh

/-- The separating objective as a real-linear map on moments. -/
def score (b : Fin 4 → ℝ) (a : Fin 6 → ℝ) : Moment →ₗ[ℝ] ℝ where
  toFun := fourObjective b a
  map_add' := by
    intro m n
    have he (i) : edgeMoments (m+n) i = edgeMoments m i + edgeMoments n i := by
      fin_cases i <;> rfl
    simp only [fourObjective, he, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' := by
    intro c m
    have he (i) : edgeMoments (c • m) i = c * edgeMoments m i := by fin_cases i <;> rfl
    simp only [fourObjective, he, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add,
      Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

end SynchronousBinary.FourExact
