import SynchronousBinary.Six.Analysis.SixPartitionScores
import SynchronousBinary.Matrix.Projections.MatrixProjectionRankBounds
import SynchronousBinary.Shared.Projections.ProjectionCornerMatrices

/-! Compression of an actual matrix PVM to the projection p=(1+R)/2. We track
its nonzero rank explicitly: simply normalizing by the ambient dimension here
would not prove the support-charge inequality. -/
noncomputable section
namespace SynchronousBinary.Six
open Matrix MatrixAnalysis
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {I : Type*} [Fintype I]

lemma partitionScore_zero {d : ℕ} (F : Resolution I (CMatrix d)) (w : Moments I) (l c : I → ℝ)
    (hc : ∀ i, 0 ≤ c i) : partitionScore (mTrace d) F 0 w l c ≤ 0 := by
  simp only [partitionScore, zero_mul, map_zero, mul_zero, Finset.sum_const_zero, add_zero, zero_sub, neg_nonpos]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (matrixTraceReal_nonneg d (F.isProj i).nonneg)

/-- A strictly positive score at threshold B gives a genuine nonzero full matrix
corner with an effect score strictly above B. -/
theorem compress_partition_score {d : ℕ} (hd : 0 < d) (F : Resolution I (CMatrix d)) (p : CMatrix d)
    (hp : IsStarProjection p) (w : Moments I) (l c : I → ℝ) (hc : ∀ i, 0 ≤ c i) (B : ℝ)
    (win : 0 < partitionScore (mTrace d) F p w (fun i => l i-B) c) :
    ∃ r : ℕ, 0 < r ∧ ∃ T : SupportedEffects I (CMatrix r), B < effectScore (mTrace r) T w l c := by
  classical
  have hn : p ≠ 0 := fun e => (not_lt_of_ge (partitionScore_zero F w _ c hc)) (e ▸ win)
  obtain ⟨r, hr, G, hGi, hG, htrace⟩ := exists_projection_frame hp hn
  let T (i : I) := Gᴴ*F.proj i*G
  have hT (i) : 0 ≤ T i := Matrix.nonneg_iff_posSemidef.mpr ((F.isProj i).nonneg.posSemidef.conjTranspose_mul_mul_same G)
  have sumT : ∑ i, T i = 1 := by simp only [T, ← Matrix.sum_mul, ← Matrix.mul_sum, F.total, Matrix.mul_one, hGi]
  let E : SupportedEffects I (CMatrix r) := ⟨T, fun i => matrixRealSupport (T i), hT, sumT,
    fun i => matrixRealSupport_isStarProjection _, fun i => matrixRealSupport_mul (hT i).isSelfAdjoint.isHermitian⟩
  let z := (r:ℝ)/d
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hz : 0 < z := div_pos hr' hd'
  have scale (x : ℝ) : z*(x/r) = x/d := by dsimp [z]; field_simp
  have mass : mTrace d p = z := by change p.trace.re / d = _; rw [htrace, Complex.natCast_re]
  have pair (i j) : z*mTrace r (T i*T j) = mTrace d (p*F.proj i*p*F.proj j) := by
    have e : T i*T j = (Gᴴ*F.proj i*p*F.proj j)*G := by
      calc _ = Gᴴ*F.proj i*(G*Gᴴ)*F.proj j*G := by simp only [T, Matrix.mul_assoc]
           _ = _ := by rw [hG]
    change z*((T i*T j).trace.re/r) = _
    rw [scale, e, Matrix.trace_mul_comm _ G, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hG]
    rfl
  have marginal (i) : z*mTrace r (T i) = mTrace d (p*F.proj i) := by
    change z*((Gᴴ*F.proj i*G).trace.re/r) = _
    rw [scale, Matrix.trace_mul_comm _ G, ← Matrix.mul_assoc, hG]; rfl
  have cost (i) : z*mTrace r (E.cover i) ≤ mTrace d (F.proj i) := by
    have rank : (E.cover i).rank ≤ (F.proj i).rank :=
      (matrix_cfc_rank_le (hT i).isSelfAdjoint.isHermitian (fun v : ℝ => if v=0 then 0 else 1) (by simp)).trans
        ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right Gᴴ (F.proj i)))
    rw [mTrace_apply, mTrace_apply, matrixTraceReal_projection_rank r (E.projection i), matrixTraceReal_projection_rank d (F.isProj i), scale]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr rank) hd'.le
  have lower : (∑ i, c i*(z*mTrace r (E.cover i))) ≤ ∑ i, c i*mTrace d (F.proj i) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (cost _) (hc _)
  have tm : (∑ i, mTrace r (T i)) = 1 := by rw [← map_sum, sumT, mTrace_one hr]
  have total : (∑ i,B*(z*mTrace r (T i))) = z*B := by simp only [← Finset.mul_sum, tm, mul_one]; ring
  unfold partitionScore at win
  simp_rw [← pair, ← marginal, sub_mul] at win
  rw [Finset.sum_sub_distrib, total] at win
  refine ⟨r,hr,E,(mul_lt_mul_iff_right₀ hz).mp ?_⟩
  change z*B < z*((∑ i,∑ j, w i j*mTrace r (T i*T j))+(∑ i, l i*mTrace r (T i)) - ∑ i,c i*mTrace r (E.cover i))
  simp only [mul_sub, mul_add, Finset.mul_sum, mul_left_comm z]
  linarith only [lower, win]

end SynchronousBinary.Six
