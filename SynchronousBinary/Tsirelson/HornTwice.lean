import SynchronousBinary.Tsirelson.HornTwiceGrid
import SynchronousBinary.Tsirelson.HornTwiceCount

/-! Two successive transpositions: the first rounding costs one
mesh step in norm. The second recovers every original power moment,
with a uniform one-step bound even for arbitrarily high powers. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace SynchronousBinary.Tsirelson.Weighted.Horn
open MatrixAnalysis Rigid.LinearRepair Twice
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator CStarAlgebra

theorem transpose_twice {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {D d : ℕ} (hD : 0 < D) (_hd : 0 < d) (τ : A →ₚ[ℂ] ℂ) (h1 : τ 1 = 1)
    (E : Partition A (D+1)) (B : Partition (CMatrix d) D) (hB : Uniform B) :
    ∃ F : Partition (CMatrix d) (D+1),
      ‖F.grid - B.diag (E.tail τ)‖ ≤ (1:ℝ)/D ∧
      ∀ {e : ℕ} (Y : Partition (CMatrix e) D), Uniform Y → ∀ k : ℕ,
      |(normalizedTrace ((Y.diag (F.tail (matrixTrace d)))^k)).re -
        (τ (E.grid^k)).re| ≤ (1:ℝ)/D := by
  let f := rounded (E.tail τ) (E.tail_mem τ h1)
  refine ⟨group B f,round_grid hD B _ (E.tail_mem τ h1),?_⟩
  intro e Y hY k
  rw [uniform_power Y hY,Partition.grid,diag_pow,diag_trace]
  simp only [group_tail B hB]
  exact count_twice hD (fun a => (τ (E.P a)).re)
    (fun a => (Complex.nonneg_iff.mp (τ.map_nonneg (E.proj a).nonneg)).1)
    (mass_total E τ h1) f (fun _ => rfl) k

end SynchronousBinary.Tsirelson.Weighted.Horn
