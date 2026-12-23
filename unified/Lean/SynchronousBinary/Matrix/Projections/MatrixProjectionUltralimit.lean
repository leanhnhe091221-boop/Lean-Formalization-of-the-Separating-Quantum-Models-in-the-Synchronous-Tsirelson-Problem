import SynchronousBinary.Matrix.Ultraproducts.MatrixUltraproductVonNeumann
import SynchronousBinary.Matrix.Projections.MatrixProjectionSequence
import SynchronousBinary.Definitions.Tables

/-! Matrix projection moment limits have exact, faithful normal von Neumann
models on the trace Hilbert space of the actual matrix quotient. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open Filter
open scoped Topology ComplexOrder
variable {ι : Type*}

theorem projection_sequence_normal_realization (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (P : (n : ℕ) → ι → CMatrix (dims n)) (hP : ∀ n i, IsStarProjection (P n i))
    (m : Moments ι)
    (hm : ∀ i j, Tendsto (fun n => (normalizedTrace (P n i*P n j)).re)
      (U : Filter ℕ) (𝓝 (m i j))) :
    ∃ (M : VonNeumannAlgebra (MatrixTraceHilbert dims hd U))
      (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
      (F : MatrixTracialQuotient dims (U : Filter ℕ) ≃⋆ₐ[ℂ] M.toStarSubalgebra)
      (Q : ι → M.toStarSubalgebra),
      τ 1=1 ∧ (∀ a b, τ (a*b)=τ (b*a)) ∧
      (∀ a, τ (star a*a)=0 → a=0) ∧ VonNeumannProjection.NormalOnPositive M τ ∧
      (∀ x, τ (F x)=matrixUltratrace dims hd U x) ∧
      (∀ i, IsStarProjection (Q i)) ∧ ∀ i j, (τ (Q i*Q j)).re=m i j := by
  obtain ⟨M,τ,F,h1,htr,hfaith,hnormal,hF⟩ := exists_normal_matrix_ultraproduct dims hd U hU
  let B (i : ι) := boundedProjectionSequence dims (fun n => P n i) (fun n => hP n i)
  let G := F.toStarAlgHom.comp (matrixQuotientStarAlgHom dims (U : Filter ℕ))
  refine ⟨M,τ,F,(fun i => G (B i)),h1,htr,hfaith,hnormal,hF,?_,?_⟩
  · intro i
    exact (boundedProjectionSequence_isProjection dims _ _).map G
  · intro i j
    rw [← map_mul]
    change (τ (F (matrixQuotientMk dims (U : Filter ℕ) (B i*B j)))).re=m i j
    rw [hF,matrixUltratrace_mk]
    exact tendsto_nhds_unique
      (Complex.continuous_re.continuousAt.tendsto.comp
        (matrixSequenceUltratrace_tendsto dims hd U (B i*B j))) (hm i j)

theorem matrixApproximable_normal_ultraproduct_realization (m : Moments ι)
    (hm : MatrixApproximable m) :
    ∃ (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
      (M : VonNeumannAlgebra (MatrixTraceHilbert dims hd (hyperfilter ℕ)))
      (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
      (F : MatrixTracialQuotient dims (hyperfilter ℕ : Filter ℕ) ≃⋆ₐ[ℂ] M.toStarSubalgebra)
      (Q : ι → M.toStarSubalgebra),
      τ 1=1 ∧ (∀ a b, τ (a*b)=τ (b*a)) ∧
      (∀ a, τ (star a*a)=0 → a=0) ∧ VonNeumannProjection.NormalOnPositive M τ ∧
      (∀ x, τ (F x)=matrixUltratrace dims hd (hyperfilter ℕ) x) ∧
      (∀ i, IsStarProjection (Q i)) ∧ ∀ i j, (τ (Q i*Q j)).re=m i j := by
  classical
  have hex (n : ℕ) : ∃ (d : ℕ) (_hd : 0 < d) (P : ι → CMatrix d),
      (∀ i, IsMatrixProjection (P i)) ∧
      ∀ i j, |m i j-matrixMoments P i j| < 1/((n:ℝ)+1) := by
    obtain ⟨m',⟨d,hd,P,hP,rfl⟩,he⟩ := hm (1/((n:ℝ)+1)) (by positivity)
    exact ⟨d,hd,P,hP,he⟩
  choose dims hd P hP he using hex
  refine ⟨dims,hd,?_⟩
  apply projection_sequence_normal_realization dims hd (hyperfilter ℕ) Nat.hyperfilter_le_atTop P
  · intro n i
    exact ⟨(hP n i).1,(hP n i).2⟩
  · intro i j
    apply Filter.Tendsto.mono_left _ Nat.hyperfilter_le_atTop
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨n,hn⟩ := eventually_atTop.mp
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε))
    refine ⟨n,fun k hk => ?_⟩
    have htrace : (normalizedTrace (P k i*P k j)).re=matrixMoments (P k) i j := by
      simp [normalizedTrace,matrixMoments,Complex.div_natCast_re]
    rw [htrace,Real.dist_eq,abs_sub_comm]
    exact (he k i j).trans (hn k hk)

end SynchronousBinary.MatrixAnalysis
