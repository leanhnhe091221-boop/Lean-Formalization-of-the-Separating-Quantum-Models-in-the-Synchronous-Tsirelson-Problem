import SynchronousBinary.Tsirelson.ResponseTrace
import SynchronousBinary.Tsirelson.ResponseHessian
import SynchronousBinary.Tsirelson.ResponseCorner
import SynchronousBinary.Tsirelson.ResponseContrast
import SynchronousBinary.MatrixProjectionUltralimit
import SynchronousBinary.TraceFiniteness

/-! §§12–13. Quantitative estimates and the matrix-limit interpretation of
the face reduction. See ResponseFace for the exact transition hypotheses. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.Tsirelson.Response
open MatrixAnalysis Filter Topology
open scoped ComplexOrder

/-- The final absorption in Lemma 12.2, with explicit constants. -/
theorem stability_bound (h s C a gain : ℝ) (hc : 0 < C) (hs : h ≤ C*s)
    (hh : 0 ≤ h) (ha : a*C^2 ≤ 1/4) (hg : s^2/2 - a*h^2 ≤ gain) :
    h^2/(4*C^2) ≤ gain := by
  have hsq := pow_le_pow_left₀ hh hs 2
  rw [mul_pow] at hsq
  rw [div_le_iff₀ (by positivity : 0 < 4*C^2)]
  linarith only [hsq, mul_le_mul_of_nonneg_right ha (sq_nonneg h),
    mul_le_mul_of_nonneg_right hg (sq_nonneg C)]

/-- Near-minimizers move by at most a constant multiple of t. -/
theorem velocity_bound (h t c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hh : c*h^2 ≤ C*t*h + c*t^2) : h ≤ (C/c + 1)*t := by
  by_contra! hsmall
  have hlarge : t < h := by
    nlinarith [mul_nonneg (div_nonneg hC hc.le) ht]
  have hmain : C*t + c*t < c*h := by
    have he := mul_lt_mul_of_pos_left hsmall hc
    rw [← mul_assoc, mul_add, mul_div_cancel₀ _ hc.ne', mul_one] at he
    linarith
  linarith only [hh, mul_lt_mul_of_pos_right hmain (ht.trans_lt hlarge),
    mul_le_mul_of_nonneg_left hlarge.le (mul_nonneg hc.le ht)]

/-- (12.6) with explicit Taylor remainder constants for the backwards rotations. -/
theorem rotation_bound (t G J K p q a b c : ℝ) (ht : 0 < t)
    (hG : t*J - t^2*K/2 - c*t^3 ≤ G)
    (hJ : |J - t*p| ≤ a*t^2) (hK : |K - q| ≤ b*t) :
    p - q/2 - (a+b/2+c)*t ≤ G/t^2 := by
  rw [le_div_iff₀ (sq_pos_of_pos ht)]
  linarith only [hG, mul_le_mul_of_nonneg_left (abs_le.mp hJ).1 ht.le,
    mul_le_mul_of_nonneg_left (abs_le.mp hK).2 (sq_nonneg t)]

variable {d : ℕ}

/-- Zero variance enforces the same scalar sum in *every* faithful
realization of the moment matrix, not only the one in ScalarSum. -/
theorem ScalarSum.realization {m : Data d} {η : ℝ} (h : ScalarSum η m)
    (r : NormalTracialRealization m) :
    (∑ i, r.projections i) = (η : ℂ) • (1 : r.algebra.toStarSubalgebra) := by
  apply sub_eq_zero.mp
  apply r.faithful
  apply Complex.ext
  · exact (loss_eq η r).symm.trans ((loss_zero_iff η ⟨r⟩).mpr h)
  · exact (Complex.nonneg_iff.mp (r.trace.map_nonneg (star_mul_self_nonneg _))).2.symm

/-- Realize the minimization comparison from (13.2) in an actual tracial
ultraproduct, preserving the fixed sum exactly. -/
theorem FaceTransfers.ultraproduct {M : Data d} (h : FaceTransfers M)
    (η : ℝ) (l : Fin d → ℝ) (m : Data d) (hm : ScalarSum η m) :
    ∃ (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
      (Q : Fin d → MatrixTracialQuotient dims (hyperfilter ℕ : Filter ℕ)),
      (∀ i, IsStarProjection (Q i)) ∧ (∑ i, Q i) = (η : ℂ) • 1 ∧
      combined l M (fun i j => (matrixUltratrace dims hd (hyperfilter ℕ)
        (Q i * Q j)).re) ≤ combined l M m := by
  obtain ⟨p,hp,hscalar,he⟩ := h η l m hm
  obtain ⟨dims,hd,N,τ,F,P,h₁,htr,hf,hn,hF,hP,hp'⟩ :=
    matrixApproximable_normal_ultraproduct_realization p hp
  let r : NormalTracialRealization p :=
    { Hilbert := MatrixTraceHilbert dims hd (hyperfilter ℕ)
      algebra := N
      trace := τ
      normalized := h₁
      cyclic := htr
      faithful := hf
      normal := hn
      finite := mul_star_eq_one_of_faithful_trace τ.toLinearMap.toAddMonoidHom htr hf
      projections := P
      isProjection := hP
      moments := fun i j => (hp' i j).symm }
  refine ⟨dims,hd,fun i => F.symm (P i),fun i => (hP i).map F.symm.toStarAlgHom,?_,?_⟩
  · have eq : (∑ i, P i) = (η : ℂ) • 1 := hscalar.realization r
    rw [← map_sum, eq, map_smul, map_one]
  · have eq : (fun i j => (matrixUltratrace dims hd (hyperfilter ℕ)
        (F.symm (P i) * F.symm (P j))).re) = p := by
      funext i j
      rw [← hF, map_mul, F.apply_symm_apply, F.apply_symm_apply, hp']
    rw [eq]
    exact he

end SynchronousBinary.Tsirelson.Response
