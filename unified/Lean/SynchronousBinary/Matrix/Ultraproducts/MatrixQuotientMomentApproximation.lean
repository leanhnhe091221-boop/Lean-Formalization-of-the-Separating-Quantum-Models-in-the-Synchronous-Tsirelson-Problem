import SynchronousBinary.Matrix.Ultraproducts.MatrixQuotientProjectionLifting
import SynchronousBinary.Matrix.Analysis.MatrixUltratrace
import SynchronousBinary.Definitions.Tables

/-! A finite family of quotient projections is simultaneously approximated by
one coordinate tuple of genuine matrices. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open Filter
open scoped Topology
variable {κ ι : Type*} [Fintype ι]

theorem matrixQuotient_projection_moments_approximable (dims : κ → ℕ)
    (hd : ∀ n, 0 < dims n) (U : Ultrafilter κ)
    (Q : ι → MatrixTracialQuotient dims (U : Filter κ)) (hQ : ∀ i, IsStarProjection (Q i)) :
    MatrixApproximable (fun i j => (matrixUltratrace dims hd U (Q i*Q j)).re) := by
  classical
  choose P hP hquot using fun i => matrixQuotient_projection_lift dims (U : Filter κ) (Q i) (hQ i)
  intro ε hε
  have hev (i j : ι) : ∀ᶠ n in (U : Filter κ),
      |(matrixUltratrace dims hd U (Q i*Q j)).re-
        (normalizedTrace ((P i).val n*(P j).val n)).re|<ε := by
    have htrace : matrixSequenceUltratrace dims U (P i*P j)=matrixUltratrace dims hd U (Q i*Q j) := by
      rw [← matrixUltratrace_mk dims hd U (P i*P j),map_mul,hquot,hquot]
    have ht := Complex.continuous_re.continuousAt.tendsto.comp
      (matrixSequenceUltratrace_tendsto dims hd U (P i*P j))
    rw [htrace] at ht
    change Tendsto (fun n => (normalizedTrace ((P i).val n*(P j).val n)).re)
      (U : Filter κ) (𝓝 (matrixUltratrace dims hd U (Q i*Q j)).re) at ht
    simpa only [Function.comp_def,Real.dist_eq,abs_sub_comm] using (Metric.tendsto_nhds.mp ht) ε hε
  have hall : ∀ᶠ n in (U : Filter κ), ∀ i j,
      |(matrixUltratrace dims hd U (Q i*Q j)).re-
        (normalizedTrace ((P i).val n*(P j).val n)).re|<ε :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (hev i))
  obtain ⟨n,hn⟩ := hall.exists
  let R (i : ι) := (P i).val n
  refine ⟨matrixMoments R,⟨dims n,hd n,R,?_,rfl⟩,?_⟩
  · intro i
    exact ⟨(hP i n).isIdempotentElem.eq,(hP i n).isSelfAdjoint.star_eq⟩
  · intro i j
    simpa only [normalizedTrace,Complex.div_natCast_re,matrixMoments,R] using hn i j

end SynchronousBinary.MatrixAnalysis
