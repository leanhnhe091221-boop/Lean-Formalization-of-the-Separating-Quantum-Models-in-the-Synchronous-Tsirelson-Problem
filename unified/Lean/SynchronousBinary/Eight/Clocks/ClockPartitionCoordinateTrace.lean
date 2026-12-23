import SynchronousBinary.Eight.Clocks.ClockPartitionTrace

/-! Relating an individual matrix entry to the amplified trace norm of its spectral block. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ClockPartition
open Matrix
open scoped ComplexOrder
variable {K A : Type*} [Fintype K] [DecidableEq K]
variable [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

lemma coordinate_block (U : Matrix K K A) (i k : K) :
    (Matrix.single i i 1 : Matrix K K A)*U*Matrix.single k k 1=Matrix.single i k (U i k) := by
  ext r s
  by_cases hi : i=r <;> by_cases hk : k=s <;>
    simp [Matrix.mul_apply,Matrix.single,ite_and,apply_ite,hi,hk]

lemma coordinate_block_trace (τ : A →ₚ[ℂ] ℂ) (U : Matrix K K A) (i k : K) :
    let B := (Matrix.single i i 1 : Matrix K K A)*U*Matrix.single k k 1
    (∑ r, τ ((Bᴴ*B) r r))=τ (star (U i k)*U i k) := by
  dsimp only
  rw [coordinate_block,Matrix.conjTranspose_single,Matrix.single_mul_single_same]
  simp [Matrix.single,ite_and,apply_ite]

lemma rectangular_trace_cyclic {J : Type*} [Fintype J]
    (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (V : Matrix K J A) (W : Matrix J K A) :
    (∑ i, τ ((V*W) i i))=∑ j, τ ((W*V) j j) := by
  simp only [Matrix.mul_apply,map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  exact htr _ _

lemma compression_trace {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (p : I → J) (hp : Function.Surjective p) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a)) (g : Matrix J J A) :
    (∑ r, τ (compression p x g r r))=∑ j, τ (g j j) := by
  classical
  change (∑ r, τ (((columns (A := A) p x*g)*(columns (A := A) p x)ᴴ) r r))=_
  rw [rectangular_trace_cyclic τ htr]
  have he : (columns (A := A) p x)ᴴ*(columns (A := A) p x*g)=g := by
    rw [← Matrix.mul_assoc,columns_isometry p hp x hx hx1,Matrix.one_mul]
  rw [he]

end SynchronousBinary.ClockPartition
