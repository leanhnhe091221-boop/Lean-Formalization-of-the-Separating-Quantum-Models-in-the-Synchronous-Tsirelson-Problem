import SynchronousBinary.Six.Analysis.SixResonanceGap
import SynchronousBinary.Matrix.Spectral.MatrixPositivePartTrace

/-! The gap in `Rotation.mixedScore` in the manuscript's original normalization:
`-τ((A-B)^2) + τ(|X+Y|)` plus arbitrary marginal terms, with no auxiliary tester
in the statement. The finite-dimensional maximizer is an actual spectral cut. -/
noncomputable section
namespace SynchronousBinary.Six
open Filter Set MatrixAnalysis Rotation TracialPositivePart
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator CStarAlgebra
variable {I J A : Type*} [Fintype I] [Fintype J] [CStarAlgebra A]

def pvmField (F : Resolution I A) (a : I → ℝ) : A := ∑ i,a i • F.proj i

theorem pvmField_selfAdjoint (F : Resolution I A) (a : I → ℝ) : IsSelfAdjoint (pvmField F a) :=
  isSelfAdjoint_sum _ (fun i _ => (IsSelfAdjoint.all _).smul (F.selfAdjoint i))

private theorem field_mul (F : Resolution I A) (a b : I → ℝ) : pvmField F a*pvmField F b=pvmField F (fun i => a i*b i) := by
  classical
  unfold pvmField; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum,Finset.sum_eq_single i]
  · rw [smul_mul_assoc,mul_smul_comm,smul_smul,F.idem]
  · intro j _ ne; rw [smul_mul_assoc,mul_smul_comm,F.orth _ _ (Ne.symm ne),smul_zero,smul_zero]
  · simp

private theorem distance_field (τ : A →ₗ[ℝ] ℝ) (tr : ∀ a b, τ (a*b)=τ (b*a))
    (F : Resolution I A) (E : Resolution J A) (a : I → ℝ) (b : J → ℝ) :
    τ ((pvmField F a - pvmField E b)^2) = ∑ i,∑ j,(a i-b j)^2*τ (F.proj i*E.proj j) := by
  have ones (i) : ∑ j,τ (F.proj i*E.proj j) = τ (F.proj i) := by rw [← map_sum,← Finset.mul_sum,E.total,mul_one]
  have twos (j) : ∑ i,τ (F.proj i*E.proj j) = τ (E.proj j) := by rw [← map_sum,← Finset.sum_mul,F.total,one_mul]
  have e₁ : (∑ i,∑ j, a i^2*τ (F.proj i*E.proj j)) = ∑ i, a i^2*τ (F.proj i) := by simp only [← Finset.mul_sum,ones]
  have e₂ : (∑ i,∑ j, b j^2*τ (F.proj i*E.proj j)) = ∑ j, b j^2*τ (E.proj j) := by rw [Finset.sum_comm]; simp only [← Finset.mul_sum,twos]
  have e₃ : τ (pvmField F a*pvmField E b) = ∑ i,∑ j, a i*b j*τ (F.proj i*E.proj j) := by
    unfold pvmField; rw [Finset.sum_mul]; simp only [Finset.mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,map_smul,smul_eq_mul,mul_assoc,mul_left_comm]
  have aux (i j) : (a i-b j)^2*τ (F.proj i*E.proj j) = a i^2*τ (F.proj i*E.proj j)+b j^2*τ (F.proj i*E.proj j)-2*(a i*b j*τ (F.proj i*E.proj j)) := by ring
  rw [sq, sub_mul,mul_sub,mul_sub,map_sub,map_sub,map_sub,tr (pvmField E b) (pvmField F a),field_mul,field_mul,e₃]
  simp only [aux,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [e₁,e₂]
  simp only [← Finset.mul_sum,pvmField,map_sum,map_smul,smul_eq_mul,← sq]; ring

variable [PartialOrder A] [StarOrderedRing A]

def absoluteScore (τ : A →ₗ[ℝ] ℝ) (F : Resolution I A) (E : Resolution J A)
    (a x l : I → ℝ) (b y r : J → ℝ) :=
  -τ ((pvmField F a-pvmField E b)^2) + τ (CFC.abs (pvmField F x+pvmField E y)) +
    (∑ i,l i*τ (F.proj i)) + ∑ j,r j*τ (E.proj j)

private theorem as_positive_part (τ : A →ₗ[ℝ] ℝ) (tr : ∀ a b,τ (a*b)=τ (b*a))
    (F : Resolution I A) (E : Resolution J A) (a x l : I → ℝ) (b y r : J → ℝ) :
    absoluteScore τ F E a (fun i => x i/2) (fun i => l i+x i/2) b (fun j => y j/2) (fun j => r j+y j/2) =
      -(∑ i,∑ j,(a i-b j)^2*τ (F.proj i*E.proj j)) + τ (pvmField F x+pvmField E y)⁺ +
      (∑ i,l i*τ (F.proj i)) + ∑ j,r j*τ (E.proj j) := by
  let Z := pvmField F x+pvmField E y
  have sa : IsSelfAdjoint Z := (pvmField_selfAdjoint _ _).add (pvmField_selfAdjoint _ _)
  have half (k : ℝ) : k/2 = (2:ℝ)⁻¹*k := by ring
  have hhalf : pvmField F (fun i => x i/2)+pvmField E (fun i => y i/2) = (2:ℝ)⁻¹ • Z := by
    simp only [half,pvmField,Z,smul_add,Finset.smul_sum,mul_smul]
  have H := congrArg τ (CFC.abs_add_self Z sa)
  simp only [two_smul,map_add] at H
  have tz : τ Z = (∑ i,x i*τ (F.proj i))+(∑ j,y j*τ (E.proj j)) := by simp only [Z,pvmField,map_add,map_sum,map_smul,smul_eq_mul]
  rw [absoluteScore,distance_field τ tr,hhalf,CFC.abs_smul,map_smul,smul_eq_mul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2⁻¹)]
  change _ = _+τ Z⁺+_+_
  simp only [add_mul,Finset.sum_add_distrib,half,mul_assoc,← Finset.mul_sum]
  linarith only [H,tz]

omit [PartialOrder A] [StarOrderedRing A] in
private theorem pairing (τ : A →ₗ[ℝ] ℝ) (F : Resolution I A) (E : Resolution J A) (p : A) (x : I → ℝ) (y : J → ℝ) :
    τ (p*(pvmField F x+pvmField E y)) = (∑ i,x i*τ (p*F.proj i)) + ∑ j,y j*τ (p*E.proj j) := by
  simp only [pvmField,mul_add,Finset.mul_sum,mul_smul_comm,map_add,map_sum,map_smul,smul_eq_mul]

/-- Strict threshold formulation of `prop:res-score` in `resonance.tex`. -/
def AbsoluteComparison : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (a x l : I → ℝ) (b y r : J → ℝ) (M : FiniteModel)
    (F : Resolution I M.algebra.toStarSubalgebra) (E : Resolution J M.algebra.toStarSubalgebra),
    ∀ B : ℝ, B < absoluteScore (realPartTrace M.trace.toLinearMap) F E a x l b y r →
    ∃ d : ℕ, 0<d ∧ ∃ (F' : Resolution I (CMatrix d)) (E' : Resolution J (CMatrix d)),
      B < absoluteScore (mTrace d) F' E' a x l b y r

theorem AbsoluteComparison.toTestComparison (h : AbsoluteComparison) : ResonanceComparison := by
  intro I J _ _ a x l b y r M F E p hp B low
  let τ := realPartTrace M.trace.toLinearMap
  let Z := pvmField F x+pvmField E y
  have tr (s t) : τ (s*t)=τ (t*s) := congrArg Complex.re (M.cyclic s t)
  have le : τ (p*Z) ≤ τ Z⁺ := projection_pairing_le_posPart M.trace M.cyclic _ _ hp ((pvmField_selfAdjoint _ _).add (pvmField_selfAdjoint _ _))
  obtain ⟨d,hd,F',E',win⟩ := h I J a _ _ b _ _ M F E B (by
    rw [as_positive_part τ tr F E a x l b y r]; change B < mixedScore τ F E p a x l b y r at low
    change τ (p*(pvmField F x+pvmField E y)) ≤ τ (pvmField F x+pvmField E y)⁺ at le
    rw [pairing] at le; unfold mixedScore at low; linarith only [le,low])
  let Y := pvmField F' x+pvmField E' y
  have sa : IsSelfAdjoint Y := (pvmField_selfAdjoint _ _).add (pvmField_selfAdjoint _ _)
  let Q := matrixSpectralCut Y 0
  have pick : mTrace d (Q*Y) = mTrace d Y⁺ := by rw [mTrace_apply,matrixTraceReal_mul_comm, matrix_mul_spectralCut_zero sa.isHermitian]; rfl
  refine ⟨d,hd,F',E',Q,matrixSpectralCut_isStarProjection sa.isHermitian _,?_⟩
  rw [as_positive_part (mTrace d) (matrixTraceReal_mul_comm d)] at win
  change mTrace d (Q*(pvmField F' x+pvmField E' y)) = mTrace d (pvmField F' x+pvmField E' y)⁺ at pick
  rw [←pick,pairing] at win
  unfold mixedScore; linarith only [win]

theorem not_absoluteComparison : ¬ AbsoluteComparison := fun h => resonance_gap h.toTestComparison

/-- Explicit quantifiers for the strict two-PVM score gap. The matrix bound uses
one number B in *every* nonzero dimension for these same arrays. -/
theorem exists_absolute_gap : ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J)
    (a x l : I → ℝ) (b y r : J → ℝ) (M : FiniteModel)
    (F : Resolution I M.algebra.toStarSubalgebra) (E : Resolution J M.algebra.toStarSubalgebra) (B : ℝ),
    B < absoluteScore (realPartTrace M.trace.toLinearMap) F E a x l b y r ∧
    ∀ d : ℕ, 0<d → ∀ (F' : Resolution I (CMatrix d)) (E' : Resolution J (CMatrix d)),
      absoluteScore (mTrace d) F' E' a x l b y r ≤ B := by
  classical
  have h := not_absoluteComparison
  unfold AbsoluteComparison at h
  push Not at h
  exact h

/-- Assembly point, not an unconditional six-question theorem. The remaining
input is the implication supplied by the clock and the resonant limit. -/
theorem six_strict_of_absolute_transfer (transfer : qa (Fin 6) = qc (Fin 6) → AbsoluteComparison) :
    qa (Fin 6) ⊂ qc (Fin 6) :=
  Set.ssubset_iff_subset_ne.mpr ⟨qa_subset_qc _,fun eq => not_absoluteComparison (transfer eq)⟩

end SynchronousBinary.Six
