import SynchronousBinary.Tsirelson.SplitSchur
import SynchronousBinary.Tsirelson.SplitEliminate

/-! Restriction to a principal submatrix and application of (5.2) to
the ten-variable score. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Split
open Matrix MatrixAnalysis Filter

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {τ : A →ₗ[ℂ] ℂ} {M : Matrix ι ι ℝ}

omit [StarModule ℂ A] in
theorem Transfer.diag [DecidableEq ι] (h : Transfer τ M) (a : ι → ℝ) :
    Transfer τ (M + diagonal a) := by
  intro X hX
  obtain ⟨d,hd,Y,hY,hl,hc⟩ := h X hX
  refine ⟨d,hd,Y,hY,hl,?_⟩
  rw [score_add_coeff,score_add_coeff,score_diag,score_diag]
  refine add_le_add hc (le_of_eq ?_)
  exact Finset.sum_congr rfl fun i _ => congrArg (a i * ·) (hl i 2)

omit [StarRing A] [StarModule ℂ A] in
theorem restrict_score {e : κ → ι} (he : Function.Injective e) (M : Matrix ι ι ℝ)
    (X : ι → A) (hz : ∀ i, i ∉ Set.range e → X i = 0) :
    score τ (M.submatrix e e) (X ∘ e) = score τ M X := by
  refine Fintype.sum_of_injective e he _ _ ?_ ?_
  · intro i hi
    simp [hz i hi]
  intro i
  refine Fintype.sum_of_injective e he _ _ ?_ (fun _ => rfl)
  intro j hj
  simp [hz j hj]

omit [StarModule ℂ A] in
theorem Transfer.principal (h : Transfer τ M) {e : κ → ι} (he : Function.Injective e) :
    Transfer τ (M.submatrix e e) := by
  intro X hX
  let U := Function.extend e X (fun _ => 0)
  have hu : U ∘ e = X := funext fun i => he.extend_apply X (fun _ => 0) i
  have hz (i) (hi : i ∉ Set.range e) : U i = 0 := Function.extend_apply' _ _ i hi
  have hsa (i) : IsSelfAdjoint (U i) := by
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      change IsSelfAdjoint ((U ∘ e) j)
      rw [hu]
      exact hX j
    rw [hz i hi]
    exact IsSelfAdjoint.zero A
  obtain ⟨d,hd,Y,hY,hl,hc⟩ := h U hsa
  refine ⟨d,hd,Y ∘ e,fun i => hY (e i),?_,?_⟩
  · intro i k
    simpa only [Function.comp_apply,U,he.extend_apply] using hl (e i) k
  have hy (i) (hi : i ∉ Set.range e) : Y i = 0 := by
    apply (matrixUltratrace_faithful d hd (hyperfilter ℕ) _).mp
    apply Complex.ext
    · rw [(hY i).star_eq, ← sq,hl,hz i hi]
      simp
    · exact matrixUltratrace_gram_im d hd (hyperfilter ℕ) _
  rw [restrict_score he M Y hy, ← hu, restrict_score he M U hz]
  exact hc

namespace Cycle

def minor : Fin 3 ⊕ Fin 5 → Fin 5 ⊕ Fin 5 := Sum.elim internal terminals

theorem minor_injective : Function.Injective minor := by
  intro i j
  rcases i with i|i <;> rcases j with j|j <;>
    fin_cases i <;> fin_cases j <;> decide

def adjust : Fin 3 → ℝ := ![4+w-(12+φ)/5,4+w-(12+φ)/5,w-(12+φ)/5]

theorem adjust_matrix :
    (S Cycle.M 1 x y).submatrix minor minor + diagonal (Sum.elim adjust (fun _ => 0)) =
      fromBlocks B CT CTᵀ TT := by
  have hcc : (S Cycle.M 1 x y).submatrix internal internal + diagonal adjust = B :=
    correction.symm
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · simpa [diagonal_apply,minor] using congrArg (fun N => N i j) hcc
  · simpa [diagonal_apply,minor] using congrArg (fun N => N i j) CT_eq
  · simpa [diagonal_apply,minor] using congrArg (fun N => N i j) TC_eq
  · simpa [diagonal_apply,minor] using congrArg (fun N => N i j) TT_eq

theorem schur_transfer (ht : ∀ a b, τ (a*b) = τ (b*a))
    (h : Transfer τ (S Cycle.M 1 x y)) : Transfer τ schur := by
  have hm := (h.principal minor_injective).diag (Sum.elim adjust (fun _ => 0))
  rw [adjust_matrix] at hm
  rw [schur,TT_eq,TC_eq,CT_eq]
  exact Transfer.schur B_pd ht hm

end Cycle

end SynchronousBinary.Tsirelson.Split
