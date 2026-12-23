import SynchronousBinary.Matrix.Spectral.MatrixPositiveContractionLifting
import SynchronousBinary.Matrix.Ultraproducts.MatrixQuotientProjectionLifting
import SynchronousBinary.Shared.Projections.CornerEffectsNormalization

/-! Exact matrix corner POVM representatives, with the same ambient dimensions
and an actual projection representative of the corner identity. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open Filter
open scoped Topology MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem matrixFinite_corner_povm_lift {I : Type*} [Fintype I] [Nonempty I]
    (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (E : MatrixFiniteOperatorAlgebra dims hd U) (hE : IsStarProjection E)
    (T : I → MatrixFiniteOperatorAlgebra dims hd U)
    (hT : ∀ i, 0≤T i) (hs : ∑ i, T i=E) (hET : ∀ i, E*T i*E=T i) :
    ∃ (P : BoundedMatrixSequence dims) (B : I → BoundedMatrixSequence dims),
      (∀ n, IsStarProjection (P.val n)) ∧
      (matrixFiniteEmbedding dims hd U (matrixQuotientMk dims (U : Filter ℕ) P)=E) ∧
      (∀ i n, 0≤(B i).val n) ∧ (∀ n, ∑ i, (B i).val n=P.val n) ∧
      (∀ i n, P.val n*(B i).val n*P.val n=(B i).val n) ∧
      ∀ i, matrixFiniteEmbedding dims hd U (matrixQuotientMk dims (U : Filter ℕ) (B i))=T i := by
  classical
  let F := matrixFiniteEquiv dims hd U hU
  obtain ⟨P,hP,hPe⟩ := matrixQuotient_projection_lift dims (U : Filter ℕ) (F.symm E)
    (hE.map F.symm.toStarAlgHom)
  have hPF : matrixFiniteEmbedding dims hd U (matrixQuotientMk dims (U : Filter ℕ) P)=E := by
    rw [hPe]
    exact F.apply_symm_apply E
  have hT1 (i : I) : T i≤1 := by
    have hi : T i≤E := by
      rw [← hs]
      exact Finset.single_le_sum (fun j _ => hT j) (Finset.mem_univ i)
    exact hi.trans hE.le_one
  choose A hA he using fun i => matrixFinite_positive_contraction_lift dims hd U hU (T i) (hT i) (hT1 i)
  let D (i : I) := P*A i*P
  have hD (i : I) (n : ℕ) : 0≤(D i).val n := (hP n).isSelfAdjoint.conjugate_nonneg (hA i n).1
  have hDP (i : I) (n : ℕ) : (D i).val n≤P.val n := by
    change P.val n*(A i).val n*P.val n≤P.val n
    have h := (hP n).isSelfAdjoint.conjugate_nonneg (sub_nonneg.mpr (hA i n).2)
    simpa only [mul_sub,sub_mul,mul_one,(hP n).isIdempotentElem.eq,sub_nonneg] using h
  have hPD (i : I) (n : ℕ) : P.val n*(D i).val n*P.val n=(D i).val n := by
    change P.val n*(P.val n*(A i).val n*P.val n)*P.val n=P.val n*(A i).val n*P.val n
    simp only [← mul_assoc,(hP n).isIdempotentElem.eq]
    simp only [mul_assoc,(hP n).isIdempotentElem.eq]
  have hDF (i : I) : matrixFiniteEmbedding dims hd U (matrixQuotientMk dims (U : Filter ℕ) (D i))=T i := by
    change matrixFiniteEmbedding dims hd U (matrixQuotientMk dims (U : Filter ℕ) (P*A i*P))=T i
    rw [map_mul,map_mul,map_mul,map_mul,hPF,he,hET]
  have hsum : matrixQuotientMk dims (U : Filter ℕ) (∑ i, D i)=matrixQuotientMk dims (U : Filter ℕ) P := by
    apply matrixFiniteEmbedding_injective dims hd U
    simpa only [map_sum,hDF,hPF] using hs
  have ht : Tendsto (fun n => hsNorm ((∑ i, (D i).val n)-P.val n)) (U : Filter ℕ) (𝓝 0) := by
    have h := (matrixQuotientMk_eq_iff dims (U : Filter ℕ) (∑ i, D i) P).mp hsum
    simpa only [AddSubmonoidClass.coe_finsetSum,Finset.sum_apply] using h
  choose C hC hCs hCP hCe using fun n => normalize_corner_effects (P.val n) (hP n)
    (fun i => (D i).val n) (fun i => hD i n) (fun i => hDP i n) (fun i => hPD i n) (dims n)
  let B (i : I) : BoundedMatrixSequence dims :=
    ⟨fun n => C n i,1,zero_le_one,fun n => by
      let : NeZero (dims n) := ⟨Nat.ne_of_gt (hd n)⟩
      apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (hC n i)).mpr
      have hi : C n i≤P.val n := by
        rw [← hCs n]
        exact Finset.single_le_sum (fun j _ => hC n j) (Finset.mem_univ i)
      exact hi.trans (hP n).le_one⟩
  refine ⟨P,B,hP,hPF,(fun i n => hC n i),hCs,(fun i n => hCP n i),?_⟩
  intro i
  have hBD : matrixQuotientMk dims (U : Filter ℕ) (B i)=matrixQuotientMk dims (U : Filter ℕ) (D i) := by
    apply (matrixQuotientMk_eq_iff dims (U : Filter ℕ) (B i) (D i)).mpr
    have h := ht.const_mul 2
    rw [mul_zero] at h
    exact squeeze_zero (fun n => hsNorm_nonneg _) (fun n => hCe n i) h
  rw [hBD,hDF]

end SynchronousBinary.MatrixAnalysis
