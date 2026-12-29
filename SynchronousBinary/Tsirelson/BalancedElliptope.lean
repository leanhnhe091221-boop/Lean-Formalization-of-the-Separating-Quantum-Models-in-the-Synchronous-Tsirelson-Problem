import SynchronousBinary.Tsirelson.Definitions
import SynchronousBinary.Tsirelson.BalancedPauli
import SynchronousBinary.NormalTracialMomentModels
import SynchronousBinary.FourCStarTrace
import Mathlib.Analysis.Matrix.Order

/-! The balanced slice of D(4) and the real elliptope (§3.5). -/
noncomputable section
namespace SynchronousBinary.Tsirelson
open scoped ComplexOrder MatrixOrder
open FourGraded

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem matrix_mem_D {n : ℕ} {m : Moments (Fin n)} (h : MatrixRealizable m) : m ∈ D n := by
  have hf : m ∈ finiteNormalTracialMomentSet (Fin n) := by
    rw [finite_normal_tracial_moment_set_eq]
    exact QuantumCorrelations.matrixRealizable_finiteTracial h
  obtain ⟨r, _⟩ := hf
  exact ⟨r⟩

/-- The real Gram matrix of the symmetries is positive even outside the
balanced slice. The same argument works with any number of questions. -/
theorem symmetry_gram_psd {n : ℕ} {m : Moments (Fin n)} (hm : m ∈ D n) :
    (Matrix.of fun i j => 4 * m i j - 2 * m i i - 2 * m j j + 1).PosSemidef := by
  obtain ⟨r⟩ := hm
  obtain ⟨A, hA, ho, hs, τ, P, h₁, htr, hp, he, _⟩ := normal_model_cstar_moments r
  let S (i : Fin n) := P i + P i - 1
  have sa (i : Fin n) : star (S i) = S i := by
    simp [S, (hp i).isSelfAdjoint.star_eq]
  have hG (i j : Fin n) :
      4 * m i j - 2 * m i i - 2 * m j j + 1 = realTrace τ (S i * S j) := by
    simp only [he, S, (hp i).isIdempotentElem.eq, (hp j).isIdempotentElem.eq,
      realTrace_apply, sub_mul, add_mul, mul_sub, mul_add, one_mul, mul_one,
      map_sub, map_add, h₁, Complex.one_re]
    ring
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · apply Matrix.ext
    intro i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, hG, realTrace_apply]
    rw [htr (S j) (S i)]
  · intro x
    let X := ∑ i, x i • S i
    have hx : 0 ≤ realTrace τ (star X * X) :=
      (Complex.nonneg_iff.mp (τ.map_nonneg (star_mul_self_nonneg X))).1
    convert hx using 1 <;> try rfl
    simp only [X, dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Matrix.of_apply, hG,
      star_sum, star_smul, sa, Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [realTrace_apply, realTrace_apply, htr (S j) (S i)]
      ring

/-- Real positive semidefinite matrices admit real Gram coordinates in
the same dimension, obtained by factoring as BᵀB. -/
theorem gram_coordinates {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hg : G.PosSemidef) (hd : ∀ i, G i i = 1) :
    ∃ x : Fin n → Fin n → ℝ, (∀ i, ∑ k, x i k ^ 2 = 1) ∧
      ∀ i j, G i j = ∑ k, x i k * x j k := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hg.nonneg
  have h (i j : Fin n) : G i j = ∑ k, B k i * B k j := by
    rw [hB]
    simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose]
  refine ⟨fun i k => B k i, ?_, h⟩
  intro i
  simpa only [pow_two] using (h i i).symm.trans (hd i)

/-- A positive semidefinite candidate on the balanced slice has an
explicit matrix model of size four with normalized trace. -/
theorem balanced_PSD_realization {m : Moments (Fin 4)} (h : ∀ i, m i i = 1/2)
    (hg : (Matrix.of fun i j => 4 * m i j - 1).PosSemidef) :
    ∃ P : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ, (∀ i, IsMatrixProjection (P i)) ∧
      m = matrixMoments P := by
  obtain ⟨x, hu, hx⟩ := gram_coordinates hg (by intro i; simp [h]; norm_num)
  obtain ⟨P, hp, he⟩ := four_space_realization x hu
  refine ⟨P, hp, ?_⟩
  funext i j
  rw [he, ← hx i j, Matrix.of_apply]
  ring

/-- The affine identification of the balanced slice with the elliptope. -/
theorem balanced_mem_D_iff {m : Moments (Fin 4)} (h : ∀ i, m i i = 1/2) :
    m ∈ D 4 ↔ (Matrix.of fun i j => 4 * m i j - 1).PosSemidef := by
  constructor
  · intro hm
    convert symmetry_gram_psd hm using 1
    ext i j
    simp only [Matrix.of_apply, h i, h j]
    ring
  · intro hg
    exact matrix_mem_D ⟨4, by decide, balanced_PSD_realization h hg⟩

theorem balanced_size_four {m : Moments (Fin 4)} (hm : m ∈ D 4) (h : ∀ i, m i i = 1/2) :
    ∃ P : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ, (∀ i, IsMatrixProjection (P i)) ∧
      m = matrixMoments P :=
  balanced_PSD_realization h ((balanced_mem_D_iff h).mp hm)

end SynchronousBinary.Tsirelson
