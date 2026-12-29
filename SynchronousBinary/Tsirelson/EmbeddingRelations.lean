import SynchronousBinary.Tsirelson.EmbeddingMoments
import SynchronousBinary.ProjectionTraceIdentities
import Mathlib.Tactic.NoncommRing

/-! §17. Passing linear relations and orthogonality to a matrix limit. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

namespace SynchronousBinary.Tsirelson
open Filter MatrixAnalysis
open scoped Topology MatrixOrder ComplexOrder Matrix.Norms.L2Operator CStarAlgebra

namespace ProjectionTransfer
variable {ι A B : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    [Ring B] [StarRing B] [Algebra ℝ B] [StarModule ℝ B]

def graph (P : ι → A) (Q : ι → B) : Submodule ℝ (A × B) :=
  Submodule.span ℝ (Set.range fun i => (P i,Q i))

variable {P : ι → A} {Q : ι → B}
    {τ : A →ₗ[ℝ] ℝ} {θ : B →ₗ[ℝ] ℝ}

/-- Exact agreement on all real linear combinations, including those
used for the two oriented block tests and the triangle test. -/
theorem graph_gram (hP : ∀ i, IsStarProjection (P i)) (hQ : ∀ i, IsStarProjection (Q i))
    (hm : ∀ i j, θ (Q i * Q j) = τ (P i * P j)) {x y : A × B}
    (hx : x ∈ graph P Q) (hy : y ∈ graph P Q) :
    θ (star x.2 * y.2) = τ (star x.1 * y.1) := by
  unfold graph at hx hy
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    simp only [(hP i).isSelfAdjoint.star_eq, (hQ i).isSelfAdjoint.star_eq, hm]
  | zero_left => simp
  | zero_right => simp
  | add_left x y z _ _ _ hx hy => simp only [Prod.snd_add, Prod.fst_add, star_add, add_mul,
      map_add, hx, hy]
  | add_right x y z _ _ _ hy hz => simp only [Prod.snd_add, Prod.fst_add, mul_add,
      map_add, hy, hz]
  | smul_left a x y _ _ h =>
    change θ (star (a • x.2) * y.2) = τ (star (a • x.1) * y.1)
    simp only [star_smul, smul_mul_assoc, map_smul, h]
  | smul_right a x y _ _ h =>
    change θ (star x.2 * (a • y.2)) = τ (star x.1 * (a • y.1))
    simp only [mul_smul_comm, map_smul, h]

theorem graph_unique (hP : ∀ i, IsStarProjection (P i)) (hQ : ∀ i, IsStarProjection (Q i))
    (hm : ∀ i j, θ (Q i * Q j) = τ (P i * P j))
    (hf : ∀ x, θ (star x * x) = 0 → x = 0)
    {a : A} {b c : B} (hb : (a,b) ∈ graph P Q) (hc : (a,c) ∈ graph P Q) : b = c := by
  have hz := (graph P Q).sub_mem hb hc
  have h := graph_gram hP hQ hm hz hz
  apply sub_eq_zero.mp
  apply hf
  simpa using h

omit [StarRing A] [StarModule ℝ A] [StarModule ℝ B] in
theorem graph_orthogonal (hQ : ∀ i, IsStarProjection (Q i))
    (hm : ∀ i j, θ (Q i * Q j) = τ (P i * P j))
    (hf : ∀ x, θ (star x * x) = 0 → x = 0)
    (ht : ∀ x y, θ (x * y) = θ (y * x)) {i j : ι} (h : P i * P j = 0) : Q i * Q j = 0 := by
  apply hf
  rw [star_mul, (hQ j).isSelfAdjoint.star_eq, (hQ i).isSelfAdjoint.star_eq,
    mul_assoc, ←mul_assoc (Q i), (hQ i).isIdempotentElem.eq, ht, mul_assoc,
    (hQ j).isIdempotentElem.eq, hm, h, map_zero]

end ProjectionTransfer

/-- The diagonal selection for a countable family preserves all real
linear relations in the same quotient. -/
theorem countable_projection_transfer {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    [StarModule ℝ A] (τ : A →ₗ[ℝ] ℝ) (P : ℕ → A) (hP : ∀ i, IsStarProjection (P i))
    (h : ∀ n : ℕ, MatrixApproximable (fun i j : Fin n => τ (P i.val * P j.val))) :
    ∃ (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) (Q : ℕ → MatrixTracialQuotient d (hyperfilter ℕ : Filter ℕ)),
      (∀ i, IsStarProjection (Q i)) ∧
      (∀ i j, (matrixUltratrace d hd (hyperfilter ℕ) (Q i * Q j)).re = τ (P i * P j)) ∧
      (∀ i j, P i * P j = 0 → Q i * Q j = 0) ∧
      (∀ a b c, (a,b) ∈ ProjectionTransfer.graph P Q →
        (a,c) ∈ ProjectionTransfer.graph P Q → b = c) := by
  obtain ⟨d,hd,Q,hQ,hm⟩ := countable_matrix_limit (fun i j => τ (P i * P j)) h
  let θ := Complex.reLm.comp ((matrixUltratraceLinear d hd (hyperfilter ℕ)).restrictScalars ℝ)
  have hf (x) (hx : θ (star x * x) = 0) : x = 0 :=
    (matrixUltratrace_faithful d hd (hyperfilter ℕ) x).mp
      (Complex.ext hx (matrixUltratrace_gram_im d hd (hyperfilter ℕ) x))
  have ht (x y) : θ (x * y) = θ (y * x) :=
    congrArg Complex.re (matrixUltratrace_mul_comm d hd (hyperfilter ℕ) x y)
  refine ⟨d,hd,Q,hQ,hm,?_,?_⟩
  · intro i j hij
    exact ProjectionTransfer.graph_orthogonal hQ (τ := τ) (P := P) hm hf ht hij
  · intro a b c hb hc
    exact ProjectionTransfer.graph_unique hP hQ (τ := τ) hm hf hb hc

end SynchronousBinary.Tsirelson
