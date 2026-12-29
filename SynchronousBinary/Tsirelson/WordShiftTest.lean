import SynchronousBinary.Tsirelson.WordShiftTransfer
import SynchronousBinary.Tsirelson.FiveModels
import SynchronousBinary.Tsirelson.ScalarTransfer

/-! Proposition 9.1 in the restricted model of §4.2. Only the matching
of the moments of a single affine trial tuple is used here. The trial and
competing local charts can be chosen in distinct coefficient algebras. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Shift
open Filter ScalarTrace MatrixAnalysis
open Six.Front.DoubleLimit (U flatU flatU_atTop)
open scoped Topology ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 120000

variable {I : Type} [Fintype I] [DecidableEq I]
    {c f : I → ℝ} {K : ShiftKernel (Option I)} {κ t μ δ : ℝ}

def polar (K : ShiftKernel I) : ShiftKernel I :=
  fun i j k l => (K i j k l + K k l i j) / 2

omit [Fintype I] [DecidableEq I] in
theorem polar_symm (K : ShiftKernel I) (i j k l) :
    polar K i j k l = polar K k l i j := by rw [polar,polar,add_comm]

omit [DecidableEq I] in
theorem polar_score {A : Type*} [Ring A] [Algebra ℝ A]
    (τ : A →ₗ[ℝ] ℝ) (cyc : ∀ a b, τ (a*b) = τ (b*a)) (K : ShiftKernel (Option I))
    (f : I → ℝ) (P : Matrix (Option I) (Option I) A) :
    shiftSecond τ (polar K) f P = shiftSecond τ K f P := by
  have aux : (∑ i, ∑ k, ∑ j, ∑ l, K k l i j * τ (P i j * P k l)) =
      (∑ i, ∑ k, ∑ j, ∑ l, K i j k l * τ (P i j * P k l)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
      congrArg (K i j k l * ·) (cyc _ _)
  simp only [shiftSecond,shiftQuadratic,polar,div_mul_eq_mul_div,add_mul,← Finset.sum_div,
    Finset.sum_add_distrib,aux]
  ring

theorem competitor_of_moments (N : Model) (P : Fin 5 → N.A)
    (hp : ∀ i, IsStarProjection (P i)) (a : Parameters) (ht : 0 < t)
    (hf : face P a.w a.b t)
    (hX : MatrixApproximable (fun i j => N.real (P i * P j))) :
    ∃ (C : MatrixState U) (Q : Fin 5 → C.A), (∀ i, IsStarProjection (Q i)) ∧
      face Q a.w a.b t ∧ a.reading N.real P = a.reading C.real Q := by
  let X := fun i j => N.real (P i * P j)
  obtain ⟨d,hd,M,σ,Φ,Q,h1,htr,hfa,hno,hpr,hQ,hm⟩ :=
    (matrixApproximable_iff_normal_matrix_ultraproduct X).mp hX
  let C : MatrixState U := ⟨d,hd,M,σ,Φ,hpr,h1,htr,hfa,hno⟩
  obtain ⟨hF,hV⟩ := visible_field N.real C.real P Q a.w a.b t N.one
    (congrArg Complex.re C.unit) N.cyc C.cyclic (FourGraded.realTrace_faithful σ hfa)
    hp hQ (fun i j => (hm i j).symm) ht.ne' hf
  exact ⟨C,Q,hQ,hF,hV _ _ _ _ _⟩

theorem five_competitor (N : Model) (ha : Tested 5 N) (P : Fin 5 → N.A)
    (hp : ∀ i, IsStarProjection (P i)) (a : Parameters) (ht : 0 < t)
    (hf : face P a.w a.b t) :
    ∃ (C : MatrixState U) (Q : Fin 5 → C.A), (∀ i, IsStarProjection (Q i)) ∧
      face Q a.w a.b t ∧ a.reading N.real P = a.reading C.real Q := by
  exact competitor_of_moments N P hp a ht hf ((Restricted.InClass.refl N.space).test ha P hp)

def LocalData (N : Model) (P : Matrix (Option I) (Option I) N.A)
    (c : I → ℝ) (κ t μ δ : ℝ) (K : ShiftKernel (Option I)) (f : I → ℝ) :=
  ∃ a : Parameters, (∃ (B : Model) (Q : Fin 5 → B.A),
        MatrixApproximable (fun i j => B.real (Q i * Q j)) ∧
        (∀ i, IsStarProjection (Q i)) ∧ face Q a.w a.b t ∧
          Expansion N.real 1 P c t μ δ K f (a.reading B.real Q)) ∧
    ∀ (C : MatrixState U) (Q : Fin 5 → C.A), (∀ i, IsStarProjection (Q i)) →
      face Q a.w a.b t →
      ∃ (D : MatrixState U) (P' : Matrix (Option I) (Option I) D.A),
        IsStarProjection P' ∧ (∑ i, P' i i) = κ • (1:D.A) ∧
          Expansion D.real 1 P' c t μ δ K f (a.reading C.real Q)

lemma trace_bound (N : Model) (a : N.A) : |N.real a| ≤ 1 * ‖a‖ := by
  rw [one_mul]
  exact (Complex.abs_re_le_norm (N.τ a)).trans
    ((TracialUltrapower.norm_trace_le_traceTwoNorm N.τ N.unit a).trans
      (TracialUltrapower.traceTwoNorm_le N.τ N.unit a))

theorem local_comparison {N : Model} {P : Matrix (Option I) (Option I) N.A}
    (hp : Solution N κ P) (tp : 0 < t) (h : LocalData N P c κ t μ δ K f) :
    ∃ (D : MatrixState U) (Q : Matrix (Option I) (Option I) D.A),
      IsStarProjection Q ∧ (∑ i, Q i i) = κ • (1:D.A) ∧
      2 * (shiftLinear D.real c Q - shiftLinear N.real c P) + t * shiftSecond D.real (polar K) f Q ≤
        t * (shiftSecond N.real (polar K) f P + 2 * (1+1) * δ) := by
  obtain ⟨a,⟨B,Y,ha,hY,hf,hy⟩,hc⟩ := h
  obtain ⟨C,Z,hz,hF,hv⟩ := competitor_of_moments B Y hY a tp hf ha
  obtain ⟨D,Q,q,s,hq⟩ := hc C Z hz hF
  refine ⟨D,Q,q,s,?_⟩
  rw [polar_score D.real D.cyclic,polar_score N.real N.cyc]
  have h₁ := (abs_le.mp (expansion_bound zero_le_one (trace_bound N) N.one hp.1
    (fun _ => mul_one _) hp.2 hy)).2
  have h₂ := (abs_le.mp (expansion_bound zero_le_one (trace_bound (ofMatrix D))
    (ofMatrix D).one q (fun _ => mul_one _) s hq)).1
  rw [hv] at h₁
  change -(1 * (t * δ)) ≤ dimension I * a.reading C.real Z -
    (μ * κ + shiftLinear D.real c Q + t / 2 * shiftSecond D.real K f Q) at h₂
  linarith only [h₁,h₂]

end SynchronousBinary.Tsirelson.Word.Shift
