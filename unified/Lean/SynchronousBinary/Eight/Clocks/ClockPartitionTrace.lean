import SynchronousBinary.Eight.Clocks.ClockPartitionNormalization
import SynchronousBinary.Shared.Projections.POVMProjectionBlocks

/-! Trace-square norms of the actual blocks of the compressed projection. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ClockPartition
open Matrix
open scoped ComplexOrder
variable {I J A : Type*} [Fintype I] [Fintype J] [DecidableEq J]
variable [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

lemma trace_real_smul_sq (τ : A →ₚ[ℂ] ℂ) (r : ℝ) (a : A) :
    (τ (star ((r:ℂ) • a)*((r:ℂ) • a))).re=r^2*(τ (star a*a)).re := by
  simp only [star_smul,Complex.star_def,Complex.conj_ofReal,smul_mul_assoc,
    mul_smul_comm,smul_smul,map_smul,smul_eq_mul,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
  ring

lemma compression_block_trace (p : I → J) (hp : Function.Surjective p) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (τ : A →ₚ[ℂ] ℂ) (g : Matrix J J A) (i k : I) :
    (τ (star (compression p x g (Sum.inl i) (Sum.inr k))*
      compression p x g (Sum.inl i) (Sum.inr k))).re=
    SynchronousBinary.rho (x k)/(mass p x (p i)*mass p x (p k))*(τ (star (g (p i) (p k))*g (p i) (p k))).re := by
  rw [compression_horizontal_vertical,trace_real_smul_sq]
  congr 1
  rw [neg_sq,mul_pow,mul_pow,Real.sq_sqrt (rho_nonneg _ (hx k) (hx1 k)),
    scale_sq p x (p i) (mass_pos p hp x hx hx1 _).le,
    scale_sq p x (p k) (mass_pos p hp x hx hx1 _).le]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  ring

lemma block_trace_symmetric (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (g : Matrix J J A) (hg : IsSelfAdjoint g) (j l : J) :
    (τ (star (g j l)*g j l)).re=(τ (star (g l j)*g l j)).re := by
  have he : g l j=star (g j l) := (congrFun (congrFun hg l) j).symm
  rw [he,star_star,htr]

end SynchronousBinary.ClockPartition
