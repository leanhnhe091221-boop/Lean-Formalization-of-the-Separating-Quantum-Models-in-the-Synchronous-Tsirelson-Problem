import SynchronousBinary.Eight.Words.IntervalWordOperatorWeights
import SynchronousBinary.Eight.Clocks.ClockPartitionCoefficients
import SynchronousBinary.Eight.Compression.Estimates

/-! The coefficient error controls the actual diagonal spectral quadratic
form of every trace-one compressed projection, uniformly in its algebra. -/
namespace SynchronousBinary.IntervalWord
open Matrix
open scoped BigOperators ComplexOrder

theorem position_quadratic_error {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (Q : Fin m → Fin m → ℝ) (c₀ α : ℝ) (R : ℕ)
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (g : Matrix (Fin m) (Fin m) A) (hg : IsStarProjection g) (htrace : (∑ j, τ (g j j))=1) :
    |ClockPartition.quadratic τ 256 (positionLevel S p R)
        (ClockPartition.compression (positionLabel S p R) (positionLevel S p R) g)-
      (c₀+α*∑ j, ∑ l, Q j l*(Real.sqrt (τ (star (g j l)*g j l)).re)^2)|≤
      maxWeightError hm S p Q c₀ α R := by
  have hx := positionLevel_bounds S p hS R
  rw [ClockPartition.quadratic_compression_weights _ (positionLabel_surjective S p R) _
    (fun i => (hx i).1) (fun i => (hx i).2) τ htr g hg]
  obtain ⟨_,_,_,_,_,hs⟩ := projection_blocks_corner_povm τ htr g hg htrace
  let b := fun ij : Fin m × Fin m => (Real.sqrt (τ (star (g ij.1 ij.2)*g ij.1 ij.2)).re)^2
  have hb : ∑ ij, b ij=1 := by simpa only [b,Fintype.sum_prod_type] using hs
  have he := weighted_error
    (fun ij : Fin m × Fin m => ClockPartition.weight (positionLabel S p R) (positionLevel S p R) 256 ij.1 ij.2)
    (fun ij => c₀+α*Q ij.1 ij.2) b (maxWeightError hm S p Q c₀ α R)
    (fun ij => sq_nonneg _) hb (fun ij => position_weight_error hm S p Q c₀ α R ij.1 ij.2)
  have ha : (∑ ij : Fin m × Fin m, (c₀+α*Q ij.1 ij.2)*b ij)=
      c₀+α*∑ ij : Fin m × Fin m, Q ij.1 ij.2*b ij := by
    simp only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,hb,mul_one]
  rw [ha] at he
  simpa only [b,Fintype.sum_prod_type] using he

theorem position_compression_properties {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ)
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (g : Matrix (Fin m) (Fin m) A) (hg : IsStarProjection g) (htrace : (∑ j, τ (g j j))=1) :
    let V : Matrix (Position S p R ⊕ Position S p R) (Fin m) A :=
      ClockPartition.columns (positionLabel S p R) (positionLevel S p R)
    let G := ClockPartition.compression (positionLabel S p R) (positionLevel S p R) g
    Vᴴ*V=1 ∧ IsStarProjection G ∧ (∑ i, τ (G i i))=1 := by
  have hx := positionLevel_bounds S p hS R
  have hp := positionLabel_surjective S p R
  exact ⟨ClockPartition.columns_isometry _ hp _ (fun i => (hx i).1) (fun i => (hx i).2),
    ClockPartition.compression_isProjection _ hp _ (fun i => (hx i).1) (fun i => (hx i).2) g hg,
    (ClockPartition.compression_trace _ hp _ (fun i => (hx i).1) (fun i => (hx i).2) τ htr g).trans htrace⟩

end SynchronousBinary.IntervalWord
