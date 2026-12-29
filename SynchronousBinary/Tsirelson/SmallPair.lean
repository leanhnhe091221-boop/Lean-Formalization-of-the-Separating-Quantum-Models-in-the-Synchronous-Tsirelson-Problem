import SynchronousBinary.ProjectionCornerMatrices
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.FinCases

/-! Two projections in dimension greater than two admit a proper reducing
subspace. An eigenvector of their sum and its first projection span one. -/
noncomputable section
namespace SynchronousBinary.Tsirelson
open MatrixAnalysis Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

private theorem commutes_starProjection {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [CompleteSpace V]
    (W : Submodule ℂ V) {P : V →L[ℂ] V} (hp : IsSelfAdjoint P)
    (hi : ∀ x ∈ W, P x ∈ W) :
    Commute W.starProjection P := by
  have h : W.starProjection * P * W.starProjection = P * W.starProjection := by
    apply ContinuousLinearMap.ext
    intro x
    exact W.starProjection_eq_self_iff.mpr (hi _ (W.starProjection_apply_mem x))
  have h' := congrArg star h
  rw [star_mul, star_mul, star_mul, hp.star_eq, (isSelfAdjoint_starProjection W).star_eq,
    ← mul_assoc, h] at h'
  exact h'.symm

theorem two_projections_reduce {d : ℕ} (hd : 2 < d) (P Q : CMatrix d)
    (hp : IsStarProjection P) (hq : IsStarProjection Q) :
    ∃ E : CMatrix d, IsStarProjection E ∧ E ≠ 0 ∧ E ≠ 1 ∧ Commute E P ∧ Commute E Q := by
  classical
  have : NeZero d := ⟨by omega⟩
  let V := EuclideanSpace ℂ (Fin d)
  let e := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
  let p := e P
  let q := e Q
  have hp' : IsStarProjection p := hp.map e
  have hq' : IsStarProjection q := hq.map e
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (p + q).toLinearMap
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  have hv' : p v + q v = a • v := hv.apply_eq_smul
  let u : Fin 2 → V := ![v, p v]
  let W := Submodule.span ℂ (Set.range u)
  have hvW : v ∈ W := Submodule.subset_span ⟨0, rfl⟩
  have hpW : p v ∈ W := Submodule.subset_span ⟨1, rfl⟩
  have hqv : q v = a • v - p v := by rw [← hv']; abel
  have hqW : q v ∈ W := hqv.symm ▸ W.sub_mem (W.smul_mem _ hvW) hpW
  have hpv : p (p v) = p v := DFunLike.congr_fun hp'.isIdempotentElem.eq v
  have hqq : q (q v) = q v := DFunLike.congr_fun hq'.isIdempotentElem.eq v
  have hqp : q (p v) = a • q v - q v := by
    rw [show p v = a • v - q v by rw [← hv']; abel, map_sub, map_smul, hqq]
  have hP : ∀ x ∈ W, p x ∈ W := by
    change W ≤ W.comap p.toLinearMap
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change p (u i) ∈ W
    fin_cases i
    · exact hpW
    · change p (p v) ∈ W
      rw [hpv]
      exact hpW
  have hQ : ∀ x ∈ W, q x ∈ W := by
    change W ≤ W.comap q.toLinearMap
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change q (u i) ∈ W
    fin_cases i
    · exact hqW
    · change q (p v) ∈ W
      rw [hqp]
      exact W.sub_mem (W.smul_mem _ hqW) hqW
  have hne : W.starProjection ≠ 0 := by
    intro he
    have h := W.starProjection_eq_self_iff.mpr hvW
    rw [he] at h
    exact hv.2 h.symm
  have hnt : W.starProjection ≠ 1 := by
    intro he
    have ht : W = ⊤ := top_unique (fun x _ => W.starProjection_eq_self_iff.mp (by rw [he]; rfl))
    have hr : Module.finrank ℂ W ≤ Fintype.card (Fin 2) := finrank_range_le_card u
    rw [ht, finrank_top, finrank_euclideanSpace, Fintype.card_fin, Fintype.card_fin] at hr
    exact hd.not_ge hr
  refine ⟨e.symm W.starProjection, isStarProjection_starProjection.map e.symm, ?_, ?_, ?_, ?_⟩
  · intro h
    exact hne (by simpa using congrArg e h)
  · intro h
    exact hnt (by simpa using congrArg e h)
  · have hc := (commutes_starProjection W hp'.isSelfAdjoint hP).map e.symm
    rw [show e.symm p = P from e.symm_apply_apply _] at hc
    exact hc
  · have hc := (commutes_starProjection W hq'.isSelfAdjoint hQ).map e.symm
    rw [show e.symm q = Q from e.symm_apply_apply _] at hc
    exact hc

end SynchronousBinary.Tsirelson
