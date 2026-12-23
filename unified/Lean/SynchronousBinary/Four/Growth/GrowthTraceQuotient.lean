import SynchronousBinary.Four.Growth.GrowthMatrixApproximation
import SynchronousBinary.Shared.Traces.TracialGNSPositiveNormality
import SynchronousBinary.Shared.Traces.VonNeumannCStarOrder

/-! Remove faithfulness from the finite-generator growth criterion through
the trace-preserving GNS map and its word-space dimension bounds. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SynchronousBinary.GrowthAnalysis
open FourWordSpan Filter Topology
open scoped ComplexOrder
variable {N : ℕ}

theorem wordSpace_algHom_map {K A B : Type*} [Field K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] (π : A →ₐ[K] B) (P : Fin N → A) (k : ℕ) :
    wordSpace (K := K) (π ∘ P) k = (wordSpace (K := K) P k).map π.toLinearMap := by
  have he (w : List (Fin N)) : wordValue (π ∘ P) w = π (wordValue P w) := by
    simp only [wordValue, map_list_prod, List.map_map]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    exact Submodule.mem_map.mpr ⟨wordValue P w, Submodule.subset_span ⟨w,hw,rfl⟩,
      (he w).symm⟩
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    change π (wordValue P w) ∈ wordSpace (K := K) (π ∘ P) k
    rw [← he]
    exact Submodule.subset_span ⟨w,hw,rfl⟩

theorem wordSpace_finrank_pos {K A : Type*} [Field K] [Ring A] [Nontrivial A]
    [Algebra K A] (P : Fin N → A) (k : ℕ) :
    1 ≤ Module.finrank K (wordSpace (K := K) P k) := by
  apply Submodule.one_le_finrank_iff.mpr
  intro h
  have h1 : (1 : A) ∈ wordSpace (K := K) P k :=
    Submodule.subset_span ⟨[],by simp,by simp [wordValue]⟩
  rw [h] at h1
  simp at h1

theorem arbitrary_tracial_subexponential_matrixApproximable
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1=1) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (P : Fin N → A) (hP : ∀ i, IsStarProjection (P i))
    (hg : Tendsto (fun n : ℕ => (Module.finrank ℂ (wordSpace (K:=ℂ) P n):ℝ)^((1:ℝ)/n))
      atTop (𝓝 1)) : MatrixApproximable (fun i j => (τ (P i*P j)).re) := by
  obtain ⟨M,ν,π,hν1,hcyc,hfaith,_,_,_,hpres,_,_⟩ :=
    TracialGNS.exists_normal_finite_vonNeumann_extension τ htr
  have hν : ν 1=1 := hν1.trans hτ
  letI : Nontrivial M.toStarSubalgebra := ⟨⟨1,0,fun h => (one_ne_zero : (1 : ℂ) ≠ 0)
    (hν.symm.trans ((congrArg ν h).trans (map_zero ν)))⟩⟩
  have hle (k : ℕ) : Module.finrank ℂ (wordSpace (K := ℂ) (fun i => π (P i)) k) ≤
      Module.finrank ℂ (wordSpace (K := ℂ) P k) := by
    change Module.finrank ℂ (wordSpace (K := ℂ) (π.toAlgHom ∘ P) k) ≤ _
    rw [wordSpace_algHom_map]
    exact Submodule.finrank_map_le _ _
  have hg' : Tendsto (fun n : ℕ =>
      (Module.finrank ℂ (wordSpace (K:=ℂ) (fun i => π (P i)) n):ℝ)^((1:ℝ)/n))
      atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
    · intro n
      exact Real.one_le_rpow (by exact_mod_cast wordSpace_finrank_pos (K := ℂ) (fun i => π (P i)) n)
        (by positivity)
    · intro n
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hle n) (by positivity)
  have h := subexponential_trace_matrixApproximable ν hν hcyc hfaith
    (fun i => π (P i)) (fun i => (hP i).map π) hg'
  simpa only [← map_mul, hpres] using h

end SynchronousBinary.GrowthAnalysis
