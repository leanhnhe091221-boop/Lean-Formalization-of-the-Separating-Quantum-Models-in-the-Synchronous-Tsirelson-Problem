import SynchronousBinary.Shared.Traces.TracialMomentCompactness
import SynchronousBinary.Four.Approximation.FourSeparation
import SynchronousBinary.Four.Approximation.FourObjectiveVariation

/-! An actual counterexample produces a faithful generic maximizing tuple
with subexponential word growth. Compactness and faithfulness are proved,
not assumed as additional hypotheses on the input tuple. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.FourGraded
open TracialWords
open scoped ComplexOrder

theorem exists_generic_maximizing_wordState {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1=1) (htr : ∀ x y, τ (x*y)=τ (y*x))
    (P : Fin 4 → A) (hP : ∀ i, IsStarProjection (P i))
    (hnot : ¬ MatrixApproximable (fun i j => (τ (P i*P j)).re)) :
    ∃ (f : List (Fin 4) → ℂ) (b : Fin 4 → ℝ) (a : Fin 6 → ℝ),
      IsTracialWordState f ∧ AlgebraicIndependent ℚ a ∧
      ¬ MatrixApproximable (wordMoments f) ∧
      IsMaxOn (fourObjective b a) (tracialMomentSet (Fin 4)) (wordMoments f) := by
  let m₀ : Moments (Fin 4) := fun i j => (τ (P i*P j)).re
  have hm₀ : m₀ ∈ tracialMomentSet (Fin 4) := cstar_moments_mem τ hτ htr P hP
  obtain ⟨b,a,ha,hsep⟩ := exists_generic_matrix_separator m₀
    (cstar_moments_admissible τ hτ htr P hP) hnot
  obtain ⟨m,hm,hmax⟩ := tracialMomentSet_isCompact.exists_isMaxOn
    ⟨m₀,hm₀⟩ (fourObjective_continuous b a).continuousOn
  obtain ⟨f,hf,rfl⟩ := hm
  refine ⟨f,b,a,hf,ha,?_,hmax⟩
  intro hfin
  exact (not_lt_of_ge (hmax hm₀)) (hsep _ hfin)

theorem wordState_maximum_subexponential_growth
    (f : List (Fin 4) → ℂ) (hf : IsTracialWordState f)
    (b : Fin 4 → ℝ) (a : Fin 6 → ℝ) (ha : AlgebraicIndependent ℚ a)
    (hmax : IsMaxOn (fourObjective b a) (tracialMomentSet (Fin 4)) (wordMoments f)) :
    Filter.Tendsto (fun n : ℕ =>
      (Module.finrank ℂ (FourWordSpan.wordSpace (K := ℂ) (gnsProjection f hf) n) : ℝ)^
        ((1 : ℝ)/n)) Filter.atTop (nhds 1) := by
  apply cstar_objective_maximum_subexponential_growth (gnsTrace f hf)
    (gnsTrace_one f hf) (gnsTrace_cyclic f hf) (gnsTrace_faithful f hf)
    (gnsProjection f hf) (gnsProjection_isStarProjection f hf) b a ha
  intro Q hQ
  rw [gnsTrace_moments]
  exact hmax (cstar_moments_mem (gnsTrace f hf) (gnsTrace_one f hf)
    (gnsTrace_cyclic f hf) Q hQ)

theorem counterexample_has_subexponential_realization {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1=1) (htr : ∀ x y, τ (x*y)=τ (y*x))
    (P : Fin 4 → A) (hP : ∀ i, IsStarProjection (P i))
    (hnot : ¬ MatrixApproximable (fun i j => (τ (P i*P j)).re)) :
    ∃ (f : List (Fin 4) → ℂ) (r : FaithfulTracialRealization f),
      ¬ MatrixApproximable (fun i j => (r.trace (r.projections i*r.projections j)).re) ∧
      Filter.Tendsto (fun n : ℕ =>
        (Module.finrank ℂ (FourWordSpan.wordSpace (K := ℂ) r.projections n) : ℝ)^
          ((1 : ℝ)/n)) Filter.atTop (nhds 1) := by
  obtain ⟨f,b,a,hf,ha,hnot',hmax⟩ :=
    exists_generic_maximizing_wordState τ hτ htr P hP hnot
  refine ⟨f,faithfulRealization f hf,?_,wordState_maximum_subexponential_growth f hf b a ha hmax⟩
  change ¬ MatrixApproximable (fun i j => (gnsTrace f hf (gnsProjection f hf i*gnsProjection f hf j)).re)
  rw [gnsTrace_moments]
  exact hnot'

end SynchronousBinary.FourGraded
