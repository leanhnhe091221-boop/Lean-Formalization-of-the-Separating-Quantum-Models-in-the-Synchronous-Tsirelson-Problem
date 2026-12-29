import SynchronousBinary.Tsirelson.WordShiftTaylor
import SynchronousBinary.Tsirelson.WordMatrix

/-! The finite-scale comparison in Proposition 9.1. The coordinate
hypotheses concern a single represented tuple at a time. Existence of a
competitor with the right score follows from the five-question hypothesis. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Shift
open Filter
open Six.Front.DoubleLimit (U flatU)
open scoped Topology ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

variable {I A : Type*} [Fintype I] [DecidableEq I]
variable [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

structure Parameters where
  w : Fin 4 → ℝ
  b : ℝ
  a₂ : ℝ
  a₁ : ℝ
  u : ℝ
  v : ℝ
  z : ℝ

def Parameters.reading {B : Type*} [Ring B] [Algebra ℝ B] (a : Parameters)
    (σ : B →ₗ[ℝ] ℝ) (Q : Fin 5 → B) :=
  σ (Q 4 * field Q a.w a.a₂ a.a₁ a.u a.v a.z)

def dimension (I : Type*) [Fintype I] : ℝ := Fintype.card (Option I)

def Expansion (τ : A →ₗ[ℝ] ℝ) (e : A) (P : Matrix (Option I) (Option I) A)
    (c : I → ℝ) (t μ δ : ℝ) (K : ShiftKernel (Option I)) (f : I → ℝ) (value : ℝ) :=
  ∃ T : Matrix (Option I) (Option I) A, pairing τ P T = dimension I * value ∧
    errorMass (T - firstOrder e μ t c f K P) ≤ t * δ

def CoordinateData (τ : A →ₗ[ℝ] ℝ) (e : A) (P : Matrix (Option I) (Option I) A)
    (c : I → ℝ) (κ t μ δ : ℝ) (K : ShiftKernel (Option I)) (f : I → ℝ) :=
  ∃ (a : Parameters) (m : Moments (Fin 5)) (T : NormalTracialRealization m),
    face T.projections a.w a.b t ∧
    Expansion τ e P c t μ δ K f
      (a.reading (FourGraded.realTrace T.trace).toLinearMap T.projections) ∧
    ∀ (C : MatrixState U) (Q : Fin 5 → C.A), (∀ i, IsStarProjection (Q i)) →
      face Q a.w a.b t →
      ∃ (D : MatrixState U) (P' : Matrix (Option I) (Option I) D.A),
        IsStarProjection P' ∧ (∑ i, P' i i) = κ • (1:D.A) ∧
          Expansion D.real 1 P' c t μ δ K f (a.reading C.real Q)

theorem expansion_bound {τ : A →ₗ[ℝ] ℝ} {w : ℝ} (hw : 0 ≤ w)
    (ht : ∀ a, |τ a| ≤ w * ‖a‖) {e : A} (hu : τ e = 1)
    {P : Matrix (Option I) (Option I) A} (hp : IsStarProjection P)
    (hs : ∀ i, P i i * e = P i i) {κ : ℝ} (hκ : (∑ i, P i i) = κ • e)
    {c f : I → ℝ} {t μ δ v : ℝ} {K : ShiftKernel (Option I)}
    (h : Expansion τ e P c t μ δ K f v) :
    |dimension I * v - (μ * κ + shiftLinear τ c P + (t/2) * shiftSecond τ K f P)| ≤
      w * (t * δ) := by
  obtain ⟨T,hT,hb⟩ := h
  rw [← hT]
  exact (pairing_expansion τ hw ht hu hp hs hκ μ t c f K T).trans
    (mul_le_mul_of_nonneg_left hb hw)

theorem finite_comparison (hE : E 5) {τ : A →ₗ[ℝ] ℝ} {w : ℝ} (hw : 0 ≤ w)
    (ht : ∀ a, |τ a| ≤ w * ‖a‖) {e : A} (hu : τ e = 1)
    {P : Matrix (Option I) (Option I) A} (hp : IsStarProjection P)
    (hs : ∀ i, P i i * e = P i i) {κ : ℝ} (hκ : (∑ i, P i i) = κ • e)
    {c f : I → ℝ} {t μ δ : ℝ} {K : ShiftKernel (Option I)} (tp : 0 < t)
    (data : CoordinateData τ e P c κ t μ δ K f) :
    ∃ (D : MatrixState U) (Q : Matrix (Option I) (Option I) D.A),
      IsStarProjection Q ∧ (∑ i, Q i i) = κ • (1:D.A) ∧
      2 * (shiftLinear D.real c Q - shiftLinear τ c P) + t * shiftSecond D.real K f Q ≤
        t * (shiftSecond τ K f P + 2 * (w+1) * δ) := by
  obtain ⟨a,m,T,hface,htrial,hcoord⟩ := data
  obtain ⟨d,hd,M,σ,Φ,R,h1,htr,hfa,hno,hpr,hR,_,hRface,hm⟩ :=
    matrix_field_of_E_five hE T a.w a.b t tp.ne' hface
  let C : MatrixState U := ⟨d,hd,M,σ,Φ,hpr,h1,htr,hfa,hno⟩
  obtain ⟨D,Q,hQ,hκQ,hcomp⟩ := hcoord C R hR hRface
  have he : a.reading (FourGraded.realTrace T.trace).toLinearMap T.projections =
      a.reading C.real R := hm _ _ _ _ _
  rw [he] at htrial
  refine ⟨D,Q,hQ,hκQ,?_⟩
  have hA := (abs_le.mp (expansion_bound hw ht hu hp hs hκ htrial)).2
  have hB : ∀ a, |D.real a| ≤ 1 * ‖a‖ := by
    intro x
    rw [one_mul]
    exact (Complex.abs_re_le_norm (D.τ x)).trans
      ((TracialUltrapower.norm_trace_le_traceTwoNorm D.τ D.unit x).trans
        (TracialUltrapower.traceTwoNorm_le D.τ D.unit x))
  have hC := (abs_le.mp (expansion_bound zero_le_one hB (congrArg Complex.re D.unit)
    hQ (fun _ => mul_one _) hκQ hcomp)).1
  linarith only [hA,hC]

end SynchronousBinary.Tsirelson.Word.Shift
