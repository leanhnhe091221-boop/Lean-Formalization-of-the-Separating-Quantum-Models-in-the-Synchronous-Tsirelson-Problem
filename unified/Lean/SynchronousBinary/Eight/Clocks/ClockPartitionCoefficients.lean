import SynchronousBinary.Eight.Clocks.ClockPartitionWeights
import SynchronousBinary.Eight.Clocks.ClockPartitionCoordinateTrace

/-! Actual partition isometries, compressed projections, block trace norms and their exact weights.
The analytic identification as a Taylor coefficient is a separate theorem. -/
noncomputable section
namespace SynchronousBinary.ClockPartition
open Matrix
open scoped ComplexOrder

theorem partition_coefficients {I J A : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (p : I → J) (hp : Function.Surjective p) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (g : Matrix J J A) (hg : IsStarProjection g) (γ : ℝ) :
    let V : Matrix (I ⊕ I) J A := columns p x
    let G := compression p x g
    (∀ j, 0 < mass p x j) ∧ Vᴴ*V=1 ∧ IsStarProjection G ∧
    (∑ r, τ (G r r))=(∑ j, τ (g j j)) ∧
    (∀ i k,
      let B := (Matrix.single (Sum.inl i) (Sum.inl i) 1 : Matrix (I ⊕ I) (I ⊕ I) A)*
        G*Matrix.single (Sum.inr k) (Sum.inr k) 1
      (∑ r, τ ((Bᴴ*B) r r)).re=
        SynchronousBinary.rho (x k)/(mass p x (p i)*mass p x (p k))*
          (Real.sqrt (τ (star (g (p i) (p k))*g (p i) (p k))).re)^2) ∧
    quadratic τ γ x G=∑ j, ∑ l, weight p x γ j l*(Real.sqrt (τ (star (g j l)*g j l)).re)^2 := by
  refine ⟨mass_pos p hp x hx hx1,columns_isometry p hp x hx hx1,
    compression_isProjection p hp x hx hx1 g hg,compression_trace p hp x hx hx1 τ htr g,
    ?_,quadratic_compression_weights p hp x hx hx1 τ htr g hg γ⟩
  intro i k
  dsimp only
  rw [coordinate_block_trace,compression_block_trace p hp x hx hx1 τ g,
    SynchronousBinary.positive_trace_twoNorm_sq]

end SynchronousBinary.ClockPartition
