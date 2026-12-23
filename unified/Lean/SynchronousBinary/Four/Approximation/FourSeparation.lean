import SynchronousBinary.Matrix.Spectral.MatrixMomentConvexity
import SynchronousBinary.Four.Approximation.FourGenericMaximum
import SynchronousBinary.Four.Approximation.FourCStarTrace
import Mathlib.Analysis.LocallyConvex.Separation

/-! Strict separation from the actual matrix moment closure, followed by
the paper's generic perturbation of the six off-diagonal weights. -/
noncomputable section
namespace SynchronousBinary.FourGraded

theorem linear_functional_fourObjective (f : Moments (Fin 4) →L[ℝ] ℝ) :
    ∃ (b : Fin 4 → ℝ) (c : Fin 6 → ℝ),
      ∀ m : Moments (Fin 4), (∀ i j, m i j=m j i) → f m=fourObjective b c m := by
  let E (i j : Fin 4) : Moments (Fin 4) := Pi.single i (Pi.single j 1)
  let b (i : Fin 4) := f (E i i)
  let c : Fin 6 → ℝ := ![f (E 0 1)+f (E 1 0),f (E 0 2)+f (E 2 0),
    f (E 0 3)+f (E 3 0),f (E 1 2)+f (E 2 1),
    f (E 1 3)+f (E 3 1),f (E 2 3)+f (E 3 2)]
  refine ⟨b,c,?_⟩
  intro m hm
  have hM : m=∑ i : Fin 4, ∑ j : Fin 4, m i j • E i j := by
    ext i j
    simp only [E,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    simp [ite_apply,Pi.single_apply,mul_ite]
  have hf : f m=∑ i : Fin 4, ∑ j : Fin 4, m i j*f (E i j) := by
    conv_lhs => rw [hM]
    simp only [map_sum,map_smul,smul_eq_mul]
  rw [hf]
  simp [fourObjective,edgeMoments,b,c,Fin.sum_univ_succ,
    hm 1 0,hm 2 0,hm 3 0,hm 2 1,hm 3 1,hm 3 2]
  ring

theorem exists_generic_matrix_separator (m₀ : Moments (Fin 4))
    (h₀ : Admissible m₀) (hnot : ¬ MatrixApproximable m₀) :
    ∃ (b : Fin 4 → ℝ) (a : Fin 6 → ℝ), AlgebraicIndependent ℚ a ∧
      ∀ m : Moments (Fin 4), MatrixApproximable m →
        fourObjective b a m < fourObjective b a m₀ := by
  obtain ⟨f,r,hD,hr⟩ := geometric_hahn_banach_closed_point
    (matrixApproximable_convex (ι := Fin 4)) matrixApproximable_isClosed hnot
  obtain ⟨b,c,hf⟩ := linear_functional_fourObjective f
  have hsep : ∀ m ∈ {m : Moments (Fin 4) | MatrixApproximable m},
      fourObjective b c m+(f m₀-r) ≤ fourObjective b c m₀ := by
    intro m hm
    rw [← hf m (matrixApproximable_admissible m hm).1,← hf m₀ h₀.1]
    have hh := hD m hm
    linarith
  obtain ⟨a,ha,hsep'⟩ := exists_generic_strict_separator b c _ m₀
    (admissible_edge_bound m₀ h₀)
    (fun m hm => admissible_edge_bound m (matrixApproximable_admissible m hm))
    (f m₀-r) (sub_pos.mpr hr) hsep
  exact ⟨b,a,ha,hsep'⟩

end SynchronousBinary.FourGraded
