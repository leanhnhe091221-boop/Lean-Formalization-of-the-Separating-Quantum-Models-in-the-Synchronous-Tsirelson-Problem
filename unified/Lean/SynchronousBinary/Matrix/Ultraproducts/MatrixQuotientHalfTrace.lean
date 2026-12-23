import SynchronousBinary.Matrix.Spectral.MatrixHalfRankProjection
import SynchronousBinary.Matrix.Ultraproducts.MatrixQuotientProjectionLifting
import SynchronousBinary.Matrix.Analysis.MatrixUltratrace

/-! In growing matrix dimensions every quotient projection contains an
actual quotient subprojection of exactly half its trace. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open Filter
open scoped Topology MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem matrixQuotient_projection_half_trace {ι : Type*} (dims : ι → ℕ)
    (hd : ∀ i, 0 < dims i) (U : Ultrafilter ι)
    (hgrow : Tendsto dims (U : Filter ι) atTop)
    (x : MatrixTracialQuotient dims (U : Filter ι)) (hx : IsStarProjection x) :
    ∃ y : MatrixTracialQuotient dims (U : Filter ι), IsStarProjection y ∧ y*x=y ∧
      (matrixUltratrace dims hd U y).re=(matrixUltratrace dims hd U x).re/2 := by
  classical
  obtain ⟨P,hP,hquot⟩ := matrixQuotient_projection_lift dims (U : Filter ι) x hx
  choose R hR hRP herr using fun i => exists_matrixHalfRankProjection (hd i) (hP i)
  let B := boundedProjectionSequence dims R hR
  let q := matrixQuotientStarAlgHom dims (U : Filter ι)
  refine ⟨q B,(boundedProjectionSequence_isProjection dims R hR).map q,?_,?_⟩
  · have he : B*P=B := by
      apply Subtype.ext
      funext i
      exact ((hR i).le_iff_mul_eq_left (hP i)).mp (hRP i)
    rw [← hquot]
    change q B*q P=q B
    rw [← map_mul,he]
  · have hsmall : Tendsto (fun i => 1/(dims i : ℝ)) (U : Filter ι) (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp hgrow
    have hzero : Tendsto (fun i => (normalizedTrace (R i)).re-
        (normalizedTrace (P.val i)).re/2) (U : Filter ι) (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      exact squeeze_zero (fun i => abs_nonneg _) herr hsmall
    have htP := Complex.continuous_re.continuousAt.tendsto.comp
      (matrixSequenceUltratrace_tendsto dims hd U P)
    have htB := Complex.continuous_re.continuousAt.tendsto.comp
      (matrixSequenceUltratrace_tendsto dims hd U B)
    have he := tendsto_nhds_unique (htB.sub (htP.div_const 2)) hzero
    change (matrixSequenceUltratrace dims U B).re-(matrixSequenceUltratrace dims U P).re/2=0 at he
    change (matrixSequenceUltratrace dims U B).re=(matrixUltratrace dims hd U x).re/2
    rw [← hquot,matrixUltratrace_mk]
    exact sub_eq_zero.mp he

end SynchronousBinary.MatrixAnalysis
