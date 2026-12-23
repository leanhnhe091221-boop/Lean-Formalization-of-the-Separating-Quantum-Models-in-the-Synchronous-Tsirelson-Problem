import SynchronousBinary.Eight.Clocks.ClockPartitionTrace

/-! The exact block weights of the diagonal spectral quadratic form. -/
noncomputable section
namespace SynchronousBinary.ClockPartition
open scoped ComplexOrder
variable {I J A : Type*} [Fintype I] [Fintype J] [DecidableEq J]

lemma sum_by_blocks (p : I → J) (f : I → I → ℝ) :
    (∑ i, ∑ k, f i k)=∑ j, ∑ l, ∑ i with p i=j, ∑ k with p k=l, f i k := by
  calc
    _ = ∑ j, ∑ i with p i=j, ∑ k, f i k := (Finset.sum_fiberwise _ p _).symm
    _ = ∑ j, ∑ i with p i=j, ∑ l, ∑ k with p k=l, f i k := by
      simp_rw [Finset.sum_fiberwise]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm

lemma symmetrize_blocks (p : I → J) (d : J → ℝ) (a : I → I → ℝ) (z : J → J → ℝ)
    (hz : ∀ j l, z j l=z l j) :
    (∑ i, ∑ k, a i k/(d (p i)*d (p k))*z (p i) (p k))=
      ∑ j, ∑ l, ((∑ i with p i=j, ∑ k with p k=l, (a i k+a k i)/2)/(d j*d l))*z j l := by
  have hs : (∑ i, ∑ k, a i k/(d (p i)*d (p k))*z (p i) (p k))=
      ∑ i, ∑ k, a k i/(d (p i)*d (p k))*z (p i) (p k) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_comm (d (p k)),hz (p k) (p i)]
  calc
    _ = ((∑ i, ∑ k, a i k/(d (p i)*d (p k))*z (p i) (p k))+
        ∑ i, ∑ k, a k i/(d (p i)*d (p k))*z (p i) (p k))/2 := by rw [← hs]; ring
    _ = ∑ i, ∑ k, ((a i k+a k i)/2)/(d (p i)*d (p k))*z (p i) (p k) := by
      simp only [← Finset.sum_add_distrib,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = ∑ j, ∑ l, ∑ i with p i=j, ∑ k with p k=l,
        ((a i k+a k i)/2)/(d (p i)*d (p k))*z (p i) (p k) := sum_by_blocks p _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      simp only [Finset.sum_div,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro k hk
      rw [(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hk).2]

variable [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The full block-weight identity for the actual compressed projection.
This does not assume or assert the separate second-order analytic expansion. -/
theorem quadratic_compression_weights (p : I → J) (hp : Function.Surjective p) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (g : Matrix J J A) (hg : IsStarProjection g) (γ : ℝ) :
    quadratic τ γ x (compression p x g)=
      ∑ j, ∑ l, weight p x γ j l*(Real.sqrt (τ (star (g j l)*g j l)).re)^2 := by
  simp only [quadratic,compression_block_trace p hp x hx hx1 τ g,
    SynchronousBinary.positive_trace_twoNorm_sq]
  have he (i k : I) :
      (SynchronousBinary.rho (x k)/(mass p x (p i)*mass p x (p k))*
        (τ (star (g (p i) (p k))*g (p i) (p k))).re)/(γ*x i+x k)=
      (SynchronousBinary.rho (x k)/(γ*x i+x k))/(mass p x (p i)*mass p x (p k))*
        (τ (star (g (p i) (p k))*g (p i) (p k))).re := by ring
  simp_rw [he]
  exact symmetrize_blocks p (mass p x) (fun i k => SynchronousBinary.rho (x k)/(γ*x i+x k))
    (fun j l => (τ (star (g j l)*g j l)).re) (block_trace_symmetric τ htr g hg.isSelfAdjoint)

end SynchronousBinary.ClockPartition
