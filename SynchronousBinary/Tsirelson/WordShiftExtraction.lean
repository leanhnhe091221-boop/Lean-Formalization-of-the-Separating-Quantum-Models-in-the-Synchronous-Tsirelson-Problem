import SynchronousBinary.Tsirelson.WordShiftFace
import SynchronousBinary.Tsirelson.WordEliminate
import SynchronousBinary.Tsirelson.ScalarFace
import SynchronousBinary.Tsirelson.ScalarScore

/-! From the two spectral coefficients to the two-corner score (9.6).
Both the realization of the equality case and the elimination of the least
eigenvalue are performed in the matrix-limit factor itself. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Shift
open Filter ScalarTrace
open Six.Front.DoubleLimit (U flatU flatU_atTop)
open scoped Topology ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

variable {I : Type*} [Fintype I] [DecidableEq I] {c : I → ℝ}
  {H η r : ℝ} [Fintype (Lower c H)] [Fintype (TopWord c H)]

structure Separated (c : I → ℝ) : Prop where
  inj : Function.Injective (withRoot 0 c)
  gaps : ∀ a b k l, a ≠ b →
    withRoot 0 c a - withRoot 0 c b = withRoot 0 c k - withRoot 0 c l → a = k ∧ b = l

def reduced {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₗ[ℝ] ℝ) (F : Frame c H η A) (r : ℝ)
    (K : ShiftKernel (Option I)) (f : I → ℝ) :=
  cornerScore τ (F.W r) (cutX (shiftH K) (shiftN K)) (cutY (shiftN K))
    (residual (1-r) (shiftH K) (shiftN K) (fun i => i.elim 0 f))

def offset (r : ℝ) (K : ShiftKernel (Option I)) (f : I → ℝ) :=
  balance (1-r) (shiftH K) (shiftN K) (fun i => i.elim 0 f) none * (1-r)

omit [DecidableEq I] in
lemma column_output {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (F : Frame c H η A) (rp : 0 < r)
    (hr : r * (Fintype.card (Lower c H) + η) = 1) :
    ∀ i, F.p * F.column r i = F.column r i := by
    obtain ⟨x,_⟩ := F.column_sums rp hr
    have h : ∀ i, star (F.column r i) * F.p = star (F.column r i) := by
      intro i
      have le : star (star (F.column r i)) * star (F.column r i) ≤ F.p := by
        rw [star_star]
        change X (F.column r) i ≤ _
        apply (Finset.single_le_sum (f:=X (F.column r)) (fun j _ =>
          mul_star_self_nonneg _) (Finset.mem_univ i)).trans
        rw [x, sub_smul, one_smul]
        exact sub_le_self _ (smul_nonneg rp.le F.pp.nonneg)
      have z : star (F.column r i) * (1-F.p) = 0 := by
        apply (CStarRing.star_mul_self_eq_zero_iff _).mp
        apply le_antisymm _ (star_mul_self_nonneg _)
        have h := star_left_conjugate_le_conjugate le (1-F.p)
        rw [mul_assoc _ F.p, F.pp.mul_one_sub_self, mul_zero] at h
        simpa only [star_mul,mul_assoc] using h
      rw [mul_sub,mul_one,sub_eq_zero] at z
      exact z.symm
    intro i
    simpa only [star_mul, star_star, F.pp.isSelfAdjoint.star_eq] using congrArg star (h i)

theorem second_reduced {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₗ[ℝ] ℝ) (cyc : ∀ x y, τ (x*y) = τ (y*x))
    (F : Frame c H η A) (hu : τ F.p = 1)
    (hr : r * (Fintype.card (Lower c H) + η) = 1) (rp : 0 < r)
    (K : ShiftKernel (Option I)) (hK : ∀ i j k l, K i j k l = K k l i j)
    (f : I → ℝ) (sep : Separated c) (L : A)
    (hc : Commute (Matrix.diagonal (fun i => withRoot 0 c i • (1:A) + L)) (F.P r)) :
    shiftSecond τ K f (F.P r) = offset r K f + reduced τ F r K f := by
  obtain ⟨x,y⟩ := F.column_sums rp hr
  have hi := Frame.column_support _ _ F.column_initial y
  have ho := column_output F rp hr
  obtain ⟨hH,hN,_⟩ := shift_symmetry K hK
  rw [Frame.P,shiftSecond_selection τ cyc K f c sep.inj sep.gaps L _ hc]
  exact corner_eliminate τ cyc _ _ _ _ hu hi ho x y _ _ _ hH hN

/-- The matrix realization of the second-order comparison on a word frame. -/
theorem extract_minimizer {ω : Ultrafilter ℕ} (C : MatrixState ω)
    (hc : ∀ i, 0 < c i) (hH : 0 < H) (hη : 0 < η)
    (hr : r * (Fintype.card (Lower c H) + η) = 1) (rp : 0 < r)
    (K : ShiftKernel (Option I)) (hK : ∀ i j k l, K i j k l = K k l i j)
    (f : I → ℝ) (sep : Separated c)
    (Q : Matrix (Option I) (Option I) C.A) (hQ : IsStarProjection Q)
    (hsQ : (∑ i, Q i i) = (1-r) • (1 : C.A))
    (eq : shiftLinear C.real c Q = optimum c H η r) :
    ∃ F : Frame c H η C.A, F.p = 1 ∧ C.real F.e = r ∧ F.P r = Q ∧
      shiftSecond C.real K f Q = offset r K f + reduced C.real F r K f := by
  obtain ⟨F,hp,he,hP⟩ := extract_projection C.M C.factor C.τ C.unit C.tr C.faithful
    c hc H η r hH hη hr rp Q hQ hsQ eq
  obtain ⟨L,_,hL⟩ := (projection_bound C.M C.factor C.τ C.unit C.tr C.faithful
    c hc H η r hH hr rp Q hQ hsQ).2 eq
  refine ⟨F,hp,he,hP,?_⟩
  rw [← hP] at hL ⊢
  apply second_reduced C.real C.cyclic F _ hr rp K hK f sep L hL
  rw [hp]
  exact congrArg Complex.re C.unit

end SynchronousBinary.Tsirelson.Word.Shift
