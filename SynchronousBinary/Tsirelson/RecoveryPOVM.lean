import SynchronousBinary.Tsirelson.RecoveryCycle
import SynchronousBinary.HyperfiniteCornerPOVM

/-! Exact POVM recovery in the tracial matrix ultraproduct. -/
noncomputable section
namespace SynchronousBinary.Tsirelson
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open Filter MatrixAnalysis Recovery
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- In the actual matrix quotient, positivity is expressed as a star square. -/
def MatrixLimitPOVM {I : Type} [Fintype I] (M : I → I → ℂ) : Prop :=
  ∃ (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
      (Q : I → MatrixTracialQuotient d (hyperfilter ℕ : Filter ℕ)),
    (∀ i, ∃ x, Q i = star x * x) ∧ (∑ i, Q i) = 1 ∧
    ∀ i j, matrixUltratrace d hd (hyperfilter ℕ) (Q i * Q j) = M i j

theorem matrix_limit_of_approximable {I : Type} [Fintype I] (M : Moments I)
    (h : MatrixPOVMApproximable M) : MatrixLimitPOVM (fun i j => (M i j : ℂ)) := by
  obtain ⟨d,hd,P,hp,hs,he⟩ := Hyperfinite.povm_approximable_complex_sequence M h
  have hp' (n i) : ‖P n i‖ ≤ 1 := by
    let : NeZero (d n) := ⟨(hd n).ne'⟩
    exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ (hp n i)).mpr
      (matrix_povm_component_le_one _ (hp n) (hs n) i)
  let B (i : I) : BoundedMatrixSequence d :=
    ⟨fun n => P n i,1,zero_le_one,fun n => hp' n i⟩
  let F := matrixQuotientStarAlgHom d (hyperfilter ℕ : Filter ℕ)
  refine ⟨d,hd,fun i => F (B i),?_,?_,?_⟩
  · intro i
    have hx (n : ℕ) : ∃ x, P n i = star x*x := by
      let : NeZero (d n) := ⟨(hd n).ne'⟩
      exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hp n i)
    choose X hX using hx
    have hX' (n) : ‖X n‖ ≤ 1 := by
      have h := hp' n i
      rw [hX n,CStarRing.norm_star_mul_self] at h
      nlinarith
    let Y : BoundedMatrixSequence d := ⟨X,1,zero_le_one,hX'⟩
    refine ⟨F Y,?_⟩
    rw [← map_star,← map_mul]
    exact congrArg F (Subtype.ext (funext hX))
  · have hB : ∑ i, B i = 1 := by
      apply Subtype.ext
      funext n
      simpa only [AddSubmonoidClass.coe_finsetSum,Finset.sum_apply,
        OneMemClass.coe_one,Pi.one_apply] using hs n
    rw [← map_sum,hB,map_one]
  · intro i j
    rw [← map_mul]
    change matrixUltratrace d hd (hyperfilter ℕ)
      (matrixQuotientMk d (hyperfilter ℕ : Filter ℕ) (B i * B j)) = _
    rw [matrixUltratrace_mk]
    exact tendsto_nhds_unique
      (matrixSequenceUltratrace_tendsto d hd (hyperfilter ℕ) (B i*B j))
      ((he i j).mono_left Nat.hyperfilter_le_atTop)

/-- Proposition 6.1 for an arbitrary finite outcome set, with equality
of the complex pairings, from the transfer in Theorem 5.1. -/
theorem exact_povm_of_pair_comparison (H : PairComparison)
    {I : Type} [Fintype I] [Nonempty I] {A : Type}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hn : τ 1 = 1) (ht : ∀ a b, τ (a*b)=τ (b*a))
    (T : I → A) (hp : ∀ i, 0 ≤ T i) (hs : ∑ i, T i = 1) :
    MatrixLimitPOVM (fun i j => τ (T i * T j)) := by
  have h := povmTransfer_any_index (povm_of_pair_comparison H) τ hn ht T hp hs
  convert matrix_limit_of_approximable _ h using 1
  funext i j
  apply Complex.ext
  · rfl
  · exact (Complex.nonneg_iff.mp
      (ProjectionDifference.trace_positive_product τ ht _ _ (hp i) (hp j))).2.symm

/-- Proposition 6.1 with the pentagonal instance of spectral splitting
isolated as a hypothesis. -/
theorem exact_povm_of_cycle (hsplit : PentagonSplitting) (h : C)
    {I : Type} [Fintype I] [Nonempty I] {A : Type}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hn : τ 1 = 1) (ht : ∀ a b, τ (a*b)=τ (b*a))
    (T : I → A) (hp : ∀ i, 0 ≤ T i) (hs : ∑ i, T i = 1) :
    MatrixLimitPOVM (fun i j => τ (T i * T j)) :=
  exact_povm_of_pair_comparison (comparison_of_cycle hsplit h) τ hn ht T hp hs

end SynchronousBinary.Tsirelson
