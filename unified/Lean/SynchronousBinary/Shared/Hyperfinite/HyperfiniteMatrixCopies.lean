import SynchronousBinary.Shared.Hyperfinite.HyperfiniteVonNeumann

/-! Every positive full-matrix dimension embeds unitally and trace preservingly
in the concrete factorial tower algebra. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.HyperfiniteConstruction
open Matrix MatrixAnalysis Filter
open scoped Topology ComplexOrder Kronecker Matrix.Norms.L2Operator
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
include hU

theorem intoTower_injective (n : ℕ) : Function.Injective (intoTower U hU n) := by
  intro a b hab
  have h := congrArg (intoAmbient U hU) hab
  change matrixFiniteEmbedding dims dims_pos U (stageEmbedding U hU n a)=
    matrixFiniteEmbedding dims dims_pos U (stageEmbedding U hU n b) at h
  exact stageEmbedding_injective U hU n (matrixFiniteEmbedding_injective dims dims_pos U h)

theorem every_matrix_dimension (d : ℕ) (hd : 0<d) :
    ∃ π : CMatrix d →⋆ₐ[ℂ] (towerVonNeumann U hU).toStarSubalgebra,
      Function.Injective π ∧ ∀ a, towerTrace U hU (π a)=normalizedTrace a := by
  have hdiv : d ∣ dims d := by
    rw [dims,stage_card]
    exact Nat.dvd_factorial hd (Nat.le_succ d)
  obtain ⟨q,hq⟩ := hdiv
  have hqpos : 0<q := by have h := dims_pos d; rw [hq] at h; nlinarith
  letI : NeZero q := ⟨hqpos.ne'⟩
  let e : (Fin d × Fin q) ≃ Stage d := Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod,Fintype.card_fin]
    exact hq.symm)
  let ρ : Matrix (Fin d × Fin q) (Fin d × Fin q) ℂ ≃⋆ₐ[ℂ] StageMatrix d :=
    StarAlgEquiv.ofAlgEquiv (Matrix.reindexAlgEquiv ℂ ℂ e) (fun _ => rfl)
  let π := (intoTower U hU d).comp (ρ.toStarAlgHom.comp (identityAmplification (J := Fin q)))
  refine ⟨π,(intoTower_injective U hU d).comp (ρ.injective.comp identityAmplification_injective),?_⟩
  intro a
  change towerTrace U hU (intoTower U hU d (ρ (identityAmplification (J := Fin q) a)))=_
  rw [intoTower_trace]
  calc
    stageTrace (ρ (identityAmplification (J := Fin q) a))=
        Matrix.trace (identityAmplification (J := Fin q) a)/Fintype.card (Fin d × Fin q) := by
      change Matrix.trace ((identityAmplification (J := Fin q) a).submatrix e.symm e.symm)/
        Fintype.card (Stage d)=_
      rw [trace_submatrix_equiv,← Fintype.card_congr e]
    _=normalizedTrace a := by
      simpa only [Fintype.card_fin,normalizedTrace] using identityAmplification_normalizedTrace (J := Fin q) a

theorem finiteStage_weak_density (T : (towerVonNeumann U hU).toStarSubalgebra) :
    ContinuousLinearMapWOT.ofCLM T.val ∈ closure
      (ContinuousLinearMapWOT.ofCLM '' (finiteStageUnion U hU : Set _)) := by
  apply Bicommutant.mem_weakClosure_of_bicommutant
  rw [← towerVonNeumann_coe U hU]
  exact T.property

end SynchronousBinary.HyperfiniteConstruction
