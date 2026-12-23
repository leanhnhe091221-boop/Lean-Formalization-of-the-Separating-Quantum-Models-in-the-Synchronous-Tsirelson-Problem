import SynchronousBinary.Matrix.Projections.MatrixCornerPOVMLifting
import SynchronousBinary.Shared.Projections.CornerPOVMMatrixModel

/-! Every finite POVM in a nonzero corner of the concrete matrix ultraproduct
has matrix approximable moments for the normalized corner trace. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open Filter
open scoped Topology MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem matrixFinite_representative_trace_tendsto (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
    (U : Ultrafilter ℕ) (A : BoundedMatrixSequence dims) :
    Tendsto (fun n => normalizedTrace (A.val n)) (U : Filter ℕ)
      (𝓝 (matrixFiniteTrace dims hd U
        (matrixFiniteEmbedding dims hd U (matrixQuotientMk dims (U : Filter ℕ) A)))) := by
  rw [matrixFiniteTrace_embedding,matrixUltratrace_mk]
  exact matrixSequenceUltratrace_tendsto dims hd U A

theorem matrixFinite_corner_povm_moments_approximable {I : Type*} [Fintype I] [Nonempty I]
    (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (E : MatrixFiniteOperatorAlgebra dims hd U) (hE : IsStarProjection E) (hne : E≠0)
    (T : I → MatrixFiniteOperatorAlgebra dims hd U)
    (hT : ∀ i, 0≤T i) (hs : ∑ i, T i=E) (hET : ∀ i, E*T i*E=T i) :
    MatrixPOVMApproximable (fun i j =>
      (matrixFiniteTrace dims hd U (T i*T j)).re/(matrixFiniteTrace dims hd U E).re) := by
  classical
  obtain ⟨P,B,hP,hPe,hB,hBs,hBP,hBe⟩ := matrixFinite_corner_povm_lift dims hd U hU E hE T hT hs hET
  have hrne : (matrixFiniteTrace dims hd U E).re≠0 := by
    intro hz
    have hp := matrixFiniteTrace_nonneg dims hd U E hE.nonneg
    have hc : matrixFiniteTrace dims hd U E=0 := Complex.ext hz (Complex.nonneg_iff.mp hp).2.symm
    apply hne
    apply (matrixFiniteTrace_faithful dims hd U E).mp
    simpa only [hE.isSelfAdjoint.star_eq,hE.isIdempotentElem.eq] using hc
  have htP : Tendsto (fun n => (normalizedTrace (P.val n)).re) (U : Filter ℕ)
      (𝓝 (matrixFiniteTrace dims hd U E).re) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp
      (matrixFinite_representative_trace_tendsto dims hd U P)
    simpa only [hPe,Function.comp_def] using h
  have hnP : ∀ᶠ n in (U : Filter ℕ), P.val n≠0 := by
    filter_upwards [htP.eventually (eventually_ne_nhds hrne)] with n hn
    intro hz
    apply hn
    simp only [hz,normalizedTrace,Matrix.trace_zero,zero_div,Complex.zero_re]
  apply matrixPOVMApproximable_iff.mpr
  intro ε hε
  have hev (i j : I) : ∀ᶠ n in (U : Filter ℕ),
      |(matrixFiniteTrace dims hd U (T i*T j)).re/(matrixFiniteTrace dims hd U E).re-
        ((B i).val n*(B j).val n).trace.re/(P.val n).trace.re|<ε := by
    have ht := Complex.continuous_re.continuousAt.tendsto.comp
      (matrixFinite_representative_trace_tendsto dims hd U (B i*B j))
    simp only [map_mul,hBe,Function.comp_def] at ht
    have hratio := ht.div htP hrne
    have hev := (Metric.tendsto_nhds.mp hratio) ε hε
    filter_upwards [hev] with n hn
    have hd' : (dims n : ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hd n))
    simpa only [Pi.div_apply,MulMemClass.coe_mul,Pi.mul_apply,
      normalizedTrace,Complex.div_natCast_re,Real.dist_eq,abs_sub_comm,
      div_div_div_cancel_right₀ hd'] using hn
  have hall := Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (hev i))
  obtain ⟨n,hn,he⟩ := (hnP.and hall).exists
  refine ⟨(fun i j => ((B i).val n*(B j).val n).trace.re/(P.val n).trace.re),?_,he⟩
  exact corner_povm_moments_realizable (P.val n) (hP n) hn
    (fun i => (B i).val n) (fun i => hB i n) (hBs n) (fun i => hBP i n)

end SynchronousBinary.MatrixAnalysis
