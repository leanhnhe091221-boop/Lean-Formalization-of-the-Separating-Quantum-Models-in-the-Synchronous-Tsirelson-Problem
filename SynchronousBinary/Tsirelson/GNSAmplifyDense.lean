import SynchronousBinary.Tsirelson.GNSAmplifyRound
import SynchronousBinary.Tsirelson.Embedding
import SynchronousBinary.VonNeumannAmplification
import SynchronousBinary.RepresentedAmplifiedTrace

/-! Density for finite amplifications of the GNS representation. The squared
trace seminorm of a matrix is the sum of the squared trace seminorms of its
entries. We first approximate each entry on the GNS vacuum, then round in
the original von Neumann algebra. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.GNSAmplify
open TracialGNS HilbertMatrix MatrixSpectral Filter
open Amplify (Block onEntries onEntries_apply)
open scoped ComplexOrder Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
variable (σ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, σ (a*b) = σ (b*a)) {k : ℕ}

theorem entry_approximation (x : (vonNeumannAlgebra σ htr).toStarSubalgebra) :
    ∃ a : ℕ → A, Tendsto (fun n =>
      (vonNeumannTrace σ htr (star (intoVonNeumann σ htr (a n) - x) *
        (intoVonNeumann σ htr (a n) - x))).re) atTop (𝓝 0) := by
  let v := (x : σ.GNS →L[ℂ] σ.GNS) (vacuum σ)
  have hd : DenseRange (fun a : A => (σ.toPreGNS a : σ.GNS)) := by
    apply UniformSpace.Completion.denseRange_coe.mono
    rintro _ ⟨u,rfl⟩
    exact ⟨σ.ofPreGNS u,rfl⟩
  obtain ⟨w, hw, hwv⟩ := mem_closure_iff_seq_limit.mp (hd v)
  choose a ha using hw
  refine ⟨a, ?_⟩
  have he (n) :
      (vonNeumannTrace σ htr (star (intoVonNeumann σ htr (a n) - x) *
        (intoVonNeumann σ htr (a n) - x))).re = ‖w n - v‖^2 := by
    rw [vonNeumannTrace, VonNeumannProjection.vectorTrace_star_mul]
    have hv : ((intoVonNeumann σ htr (a n) - x) : σ.GNS →L[ℂ] σ.GNS) (vacuum σ) =
        w n - v := by
      change σ.gnsStarAlgHom (a n) (vacuum σ) - v = _
      rw [left_vacuum, ← ha n]
    rw [← hv]
    exact inner_self_eq_norm_sq (𝕜:=ℂ) _
  simp_rw [he]
  simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hwv).pow 2

theorem matrix_two_norm_sq (Φ : Block k A ≃⋆ₐ[ℂ] B) (X Y : Block k A) :
    ‖(representedTrace Φ σ).toPreGNS (Φ X) - (representedTrace Φ σ).toPreGNS (Φ Y)‖^2 =
      ∑ i, ∑ j, (σ (star (X j i - Y j i) * (X j i - Y j i))).re := by
  rw [← map_sub, two_norm_sq, ← map_sub, ← map_star, ← map_mul, representedTrace_map]
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.sub_apply, map_sum, Complex.re_sum]

theorem matrix_approximation
    (Φ : Block k (vonNeumannAlgebra σ htr).toStarSubalgebra ≃⋆ₐ[ℂ] B)
    (P : Block k (vonNeumannAlgebra σ htr).toStarSubalgebra) :
    let ρ := representedTrace Φ (vonNeumannTrace σ htr)
    ∃ X : ℕ → Block k A, Tendsto (fun n =>
      ρ.toPreGNS (Φ (onEntries (intoVonNeumann σ htr) (X n)))) atTop (𝓝 (ρ.toPreGNS (Φ P))) := by
  dsimp only
  choose a ha using fun i j => entry_approximation σ htr (P j i)
  let X : ℕ → Block k A := fun n j i => a i j n
  let ρ := representedTrace Φ (vonNeumannTrace σ htr)
  let U := fun n => ρ.toPreGNS (Φ (onEntries (intoVonNeumann σ htr) (X n)))
  let V := ρ.toPreGNS (Φ P)
  have hsq : Tendsto (fun n => ‖U n - V‖^2) atTop (𝓝 0) := by
    simp only [U, V, ρ, matrix_two_norm_sq, onEntries_apply, X]
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
      fun i _ => tendsto_finsetSum Finset.univ fun j _ => ha i j
  refine ⟨X, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hsq


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem projection_approximation (N : VonNeumannAlgebra H)
    (Ψ : Block k A ≃⋆ₐ[ℂ] N.toStarSubalgebra) (τ : A →ₚ[ℂ] ℂ)
    (h1 : τ 1 = 1) (ht : ∀ a b, τ (a*b) = τ (b*a))
    (Φ : Block k (vonNeumannAlgebra τ ht).toStarSubalgebra ≃⋆ₐ[ℂ] B)
    (P : Block k (vonNeumannAlgebra τ ht).toStarSubalgebra) (hp : IsStarProjection P) :
    let ρ := representedTrace Φ (vonNeumannTrace τ ht)
    ∃ Q : ℕ → Block k A, (∀ n, IsStarProjection (Q n)) ∧
      Tendsto (fun n => ρ.toPreGNS (Φ (onEntries (intoVonNeumann τ ht) (Q n))))
        atTop (𝓝 (ρ.toPreGNS (Φ P))) := by
  dsimp only
  let ρ := representedTrace Φ (vonNeumannTrace τ ht)
  have hρ : ∀ a b, ρ (a*b) = ρ (b*a) := (representedTrace_properties Φ (vonNeumannTrace τ ht)
    ((vonNeumannTrace_one τ ht).trans h1) (vonNeumannTrace_cyclic τ ht)).2
  let φ : N.toStarSubalgebra →⋆ₐ[ℂ] B :=
    Φ.toStarAlgHom.comp ((onEntries (intoVonNeumann τ ht)).comp Ψ.symm.toStarAlgHom)
  obtain ⟨X,hX⟩ := matrix_approximation τ ht Φ P
  let x := fun n => Ψ (X n)
  have hφ (n : ℕ) : φ (x n) = Φ (onEntries (intoVonNeumann τ ht) (X n)) := by
    change Φ (onEntries (intoVonNeumann τ ht) (Ψ.symm (Ψ (X n)))) = _
    rw [Ψ.symm_apply_apply]
  refine ⟨fun n => Ψ.symm (round N (x n)),
    fun n => (round_projection N (x n)).map Ψ.symm.toStarAlgHom, ?_⟩
  apply round_tendsto ρ hρ N φ x (Φ P) (hp.map Φ.toStarAlgHom)
  simp only [hφ]
  exact hX

end SynchronousBinary.Tsirelson.GNSAmplify
