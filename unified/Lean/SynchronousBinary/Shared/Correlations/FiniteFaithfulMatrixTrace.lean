import SynchronousBinary.Shared.Correlations.FiniteDimensionalGNS
import SynchronousBinary.Shared.Correlations.FiniteDensityTracialAlgebra

/-! Remove the null trace directions of a finite matrix star subalgebra through finite GNS. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.QuantumCorrelations
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem finite_matrix_trace_faithful_extension {d : ℕ}
    (S : StarSubalgebra ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hS : IsClosed (S : Set (Matrix (Fin d) (Fin d) ℂ)))
    (τ : S →ₚ[ℂ] ℂ) (htr : ∀ X Y : S, τ (X*Y)=τ (Y*X)) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
      ∃ (M : VonNeumannAlgebra H) (ν : M.toStarSubalgebra →ₚ[ℂ] ℂ)
        (π : S →⋆ₐ[ℂ] M.toStarSubalgebra),
        FiniteDimensional ℂ H ∧ FiniteDimensional ℂ M.toStarSubalgebra ∧
        ν 1=τ 1 ∧ (∀ X Y, ν (X*Y)=ν (Y*X)) ∧
        (∀ X, ν (star X*X)=0 → X=0) ∧ VonNeumannProjection.NormalOnProjections M ν ∧
        (∀ X, ν (π X)=τ X) := by
  have hpos (X : S) : 0≤τ (star X*X) := by
    apply τ.map_nonneg
    change 0≤star (X : Matrix (Fin d) (Fin d) ℂ)*(X : Matrix (Fin d) (Fin d) ℂ)
    exact star_mul_self_nonneg _
  let L : S →ₗ[ℂ] ℂ := τ.toLinearMap
  letI : IsClosed (S : Set (Matrix (Fin d) (Fin d) ℂ)) := hS
  letI : FiniteDimensional ℂ S := FiniteDimensional.of_injective S.subtype.toLinearMap
    (fun _ _ h => Subtype.ext h)
  letI : PartialOrder S := CStarAlgebra.spectralOrder S
  letI : StarOrderedRing S := CStarAlgebra.spectralOrderedRing S
  let σ : S →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ L (by
    intro X hX
    rw [StarOrderedRing.nonneg_iff] at hX
    induction hX using AddSubmonoid.closure_induction with
    | mem X hX =>
      obtain ⟨Y,rfl⟩ := hX
      exact hpos Y
    | zero => simp
    | add X Y _ _ hX hY => simpa only [map_add] using add_nonneg hX hY)
  have hσ (X Y : S) : σ (X*Y)=σ (Y*X) := htr X Y
  have h := TracialGNS.exists_finiteDimensional_faithful_extension σ hσ
  rcases h with ⟨M,ν,π,hH,hM,h1,hcyc,hfaith,hnormal,hpres⟩
  exact ⟨σ.GNS,inferInstance,inferInstance,inferInstance,M,ν,π,hH,hM,h1,hcyc,hfaith,hnormal,hpres⟩

end SynchronousBinary.QuantumCorrelations
