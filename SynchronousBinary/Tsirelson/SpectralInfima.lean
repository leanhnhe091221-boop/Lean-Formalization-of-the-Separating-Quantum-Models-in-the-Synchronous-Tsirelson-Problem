import SynchronousBinary.Tsirelson.SpectralRounding

/-! §18.2. Return to actual matrix evaluations, including the low-degree
obstruction. This implication requires the analytic input of §§5 and 16
but no comparison theorem for words or response matrices. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band
open MatrixAnalysis Filter MeasureTheory QuantumCorrelations
open scoped ComplexOrder Matrix.Norms.L2Operator CStarAlgebra Topology
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem integral_eval (q : Polynomial ℚ) (z : System) :
    (∫ x, (q.map (algebraMap ℚ ℝ)).eval (x:ℝ) ∂law z) =
      (z.2.trace (spectralEval q (sumOp z))).re := by
  have hi (p : Polynomial ℝ) : Integrable (fun x : Interval => p.eval (x:ℝ)) (law z) :=
    (p.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport (.of_compactSpace _)
  unfold spectralEval
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add,Polynomial.eval_add,map_add,Complex.add_re]
    rw [integral_add (hi _) (hi _), hp, hq]
  | monomial n r =>
    simp only [Polynomial.map_monomial, Polynomial.eval_monomial,
      Polynomial.aeval_monomial, ← Algebra.smul_def, map_smul, smul_eq_mul]
    simp [integral_smul, law_power]

theorem map_eval {A B : Type} [Ring A] [Ring B] [StarRing A] [StarRing B]
    [Algebra ℂ A] [Algebra ℂ B] (F : A →⋆ₐ[ℂ] B) (q : Polynomial ℚ) (x : A) :
    spectralEval q (F x) = F (spectralEval q x) := by
  unfold spectralEval
  simp only [Polynomial.aeval_eq_sum_range, map_sum, map_smul, map_pow]

def repeatMatrix (d : ℕ) : CMatrix d →⋆ₐ[ℂ] BoundedMatrixSequence (fun _ : ℕ => d) where
  toFun X := ⟨fun _ => X, matrixOpNorm X, matrixOpNorm_nonneg X, fun _ => le_rfl⟩
  map_zero' := Subtype.ext (funext fun _ => rfl)
  map_one' := Subtype.ext (funext fun _ => rfl)
  map_add' _ _ := Subtype.ext (funext fun _ => rfl)
  map_mul' _ _ := Subtype.ext (funext fun _ => rfl)
  commutes' _ := Subtype.ext (funext fun _ => rfl)
  map_star' _ := Subtype.ext (funext fun _ => rfl)

theorem matrix_test_limit (q : Polynomial ℚ) (c : UpperEntry (Fin 4) → ℚ) :
    matrixSpectralValues q c ⊆ test q c '' matrixLimits := by
  rintro _ ⟨d,hd,P,hP,rfl⟩
  let D := fun _ : ℕ => d
  let hD : ∀ n, 0 < D n := fun _ => hd
  let U := hyperfilter ℕ
  let E := matrixFiniteEquiv D hD U Nat.hyperfilter_le_atTop
  let F := E.toStarAlgHom.comp ((matrixQuotientStarAlgHom D (U : Filter ℕ)).comp (repeatMatrix d))
  have ht (X : CMatrix d) : matrixFinitePositiveTrace D hD U (F X) = normalizedTrace X := by
    change matrixFiniteTrace D hD U (E (matrixQuotientMk D (U : Filter ℕ) (repeatMatrix d X))) = _
    rw [matrixFiniteEquiv_trace D hD U Nat.hyperfilter_le_atTop,matrixUltratrace_mk]
    exact tendsto_nhds_unique (matrixSequenceUltratrace_tendsto D hD U (repeatMatrix d X))
      tendsto_const_nhds
  let z : System := ⟨matrixMoments P,
    { Hilbert := MatrixTraceHilbert D hD U
      algebra := matrixVonNeumannAlgebra D hD U
      trace := matrixFinitePositiveTrace D hD U
      normalized := matrixFiniteTrace_one D hD U
      cyclic := matrixFiniteTrace_mul_comm D hD U
      faithful := fun a => (matrixFiniteTrace_faithful D hD U a).mp
      normal := matrixFiniteTrace_normal_positive D hD U
      finite := matrixFinite_isometry_unitary D hD U
      projections := fun i => F (P i)
      isProjection := fun i => (show IsStarProjection (P i) from ⟨(hP i).1,(hP i).2⟩).map F
      moments := by
        intro i j
        change matrixMoments P i j = (matrixFinitePositiveTrace D hD U (F (P i) * F (P j))).re
        rw [← map_mul, ht]
        simp [matrixMoments,normalizedTrace] }⟩
  refine ⟨z,⟨D,hD,E,matrixFiniteEquiv_trace D hD U Nat.hyperfilter_le_atTop⟩,?_⟩
  rw [test,integral_eval]
  change (matrixFinitePositiveTrace D hD U (spectralEval q (∑ i, F (P i)))).re +
    rationalScore c (matrixMoments P) = _
  rw [← map_sum, map_eval, ht]
  simp [normalizedTrace]

theorem tracial_test_values (q : Polynomial ℚ) (c : UpperEntry (Fin 4) → ℚ) :
    tracialSpectralValues q c = Set.range (test q c) := by
  ext x
  constructor
  · rintro ⟨m,r,rfl⟩
    exact ⟨⟨m,r⟩,by rw [test,integral_eval]; rfl⟩
  · rintro ⟨z,rfl⟩
    exact ⟨z.1,z.2,by rw [test,integral_eval]; rfl⟩

theorem tracial_test_lower (q : Polynomial ℚ) (c : UpperEntry (Fin 4) → ℚ) :
    BddBelow (tracialSpectralValues q c) := by
  rw [tracial_test_values]
  let p := q.map (algebraMap ℚ ℝ)
  let f := fun x : Interval => p.eval (x:ℝ)
  have hf : Continuous f := p.continuous.comp continuous_subtype_val
  obtain ⟨a,ha⟩ := (isCompact_range hf).bddBelow
  obtain ⟨b,hb⟩ := (normal_tracial_moments_compact_convex.1.image (rationalScore c).continuous).bddBelow
  refine ⟨a+b,?_⟩
  rintro _ ⟨z,rfl⟩
  refine add_le_add ?_ (hb (Set.mem_image_of_mem _ (show z.1 ∈ D 4 from ⟨z.2⟩)))
  have h := integral_mono (integrable_const (μ:=law z) a)
    (hf.integrable_of_hasCompactSupport (.of_compactSpace _)) (fun x => ha (Set.mem_range_self x))
  simpa [f,p] using h

theorem strict_test_of_failure {K : Moments (Fin 4)} (hn : ¬ ReflectionTransfer K) :
    ∃ (q : Polynomial ℚ) (c : UpperEntry (Fin 4) → ℚ), 3 ≤ q.natDegree ∧
      sInf (tracialSpectralValues q c) < sInf (matrixSpectralValues q c) := by
  obtain ⟨z,q,c,δ,hδ,h⟩ := rational_polynomial_gap hn
  have hne : (matrixSpectralValues q c).Nonempty :=
    ⟨_,1,by decide,fun _ => 0,by simp [IsMatrixProjection],rfl⟩
  have hgap : sInf (tracialSpectralValues q c) < sInf (matrixSpectralValues q c) := by
    have hm : test q c z ∈ tracialSpectralValues q c := by
      rw [tracial_test_values]; exact Set.mem_range_self z
    refine lt_of_lt_of_le ((csInf_le (tracial_test_lower q c) hm).trans_lt
      (lt_add_of_pos_right (test q c z) hδ)) (le_csInf hne ?_)
    intro x hx
    obtain ⟨w,hw,rfl⟩ := matrix_test_limit q c hx
    exact (h w hw).le
  exact ⟨q,c,spectral_gap_degree q c hgap,hgap⟩

end SynchronousBinary.Tsirelson.Band

namespace SynchronousBinary.Tsirelson

theorem spectral_test_of_estimates {K : Moments (Fin 4)} (hc : CentralEnclosure K)
    (hv : ClusterVariation K) (hs : PentagonSplitting) :
    ∃ (q : Polynomial ℚ) (c : UpperEntry (Fin 4) → ℚ), 3 ≤ q.natDegree ∧
      sInf (tracialSpectralValues q c) < sInf (matrixSpectralValues q c) := by
  apply Band.strict_test_of_failure (K:=K)
  intro ht
  obtain ⟨u,hu,hmono,hpoly,hn,hsgn⟩ := AppendixB.finite_sign_test (upperSix K) hc
  obtain ⟨M,sym,hd,h⟩ := hv u hu hmono hpoly hn ht
  apply not_cycle_of_splitting hs
  refine cycle_of_clusters M sym ?_ h
  intro i
  rw [hd]
  exact lt_trans (hsgn i).1 (by norm_num)

end SynchronousBinary.Tsirelson
