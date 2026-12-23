import SynchronousBinary.Matrix.Analysis.MatrixDirectSum
import SynchronousBinary.Matrix.Ultraproducts.MatrixSequenceTrace

/-! Tensoring with identities preserves all normalized moments and makes
matrix dimensions grow. Thus every approximable table has growing models. -/
noncomputable section
namespace SynchronousBinary
open Filter MatrixAnalysis
open scoped Kronecker Topology
variable {ι : Type*}

theorem matrixRealizable_arbitrarily_large (m : Moments ι) (hm : MatrixRealizable m) (N : ℕ) :
    ∃ (d : ℕ) (_hd : N<d) (P : ι → Matrix (Fin d) (Fin d) ℂ),
      (∀ i, IsMatrixProjection (P i)) ∧ m=matrixMoments P := by
  classical
  obtain ⟨d,hd,P,hP,rfl⟩ := hm
  let J := Fin d × Fin (N+1)
  let R (i : ι) := P i ⊗ₖ (1 : Matrix (Fin (N+1)) (Fin (N+1)) ℂ)
  let e := (Fintype.equivFin J).symm
  have hR (i : ι) : R i*R i=R i ∧ (R i).conjTranspose=R i := by
    constructor
    · simp [R,← Matrix.mul_kronecker_mul,(hP i).1]
    · simp [R,Matrix.conjTranspose_kronecker,(hP i).2]
  refine ⟨Fintype.card J,?_,fun i => (R i).submatrix e e,?_,?_⟩
  · simp only [J,Fintype.card_prod,Fintype.card_fin]
    nlinarith
  · intro i
    constructor
    · rw [Matrix.submatrix_mul_equiv,(hR i).1]
    · rw [Matrix.conjTranspose_submatrix,(hR i).2]
  · funext i j
    simp only [matrixMoments,Matrix.submatrix_mul_equiv,trace_submatrix_equiv,R,
      ← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.trace_kronecker,Matrix.trace_one,
      J,Fintype.card_prod,Fintype.card_fin,Complex.mul_re,Complex.natCast_re,
      Complex.natCast_im,mul_zero,sub_zero,Nat.cast_mul]
    have hN : (N+1 : ℝ)≠0 := by positivity
    have hd' : (d : ℝ)≠0 := by exact_mod_cast hd.ne'
    push_cast
    field_simp

theorem matrixApproximable_growing_sequence (m : Moments ι) (hm : MatrixApproximable m) :
    ∃ (dims : ℕ → ℕ) (_hd : ∀ n, 0 < dims n), Tendsto dims atTop atTop ∧
      ∃ P : (n : ℕ) → ι → CMatrix (dims n), (∀ n i, IsStarProjection (P n i)) ∧
      ∀ i j, Tendsto (fun n => (normalizedTrace (P n i*P n j)).re) atTop (𝓝 (m i j)) := by
  classical
  have hex (n : ℕ) : ∃ (d : ℕ) (_hd : n<d) (P : ι → CMatrix d),
      (∀ i, IsMatrixProjection (P i)) ∧
      ∀ i j, |m i j-matrixMoments P i j|<1/((n:ℝ)+1) := by
    obtain ⟨m',hm',he⟩ := hm (1/((n:ℝ)+1)) (by positivity)
    obtain ⟨d,hd,P,hP,rfl⟩ := matrixRealizable_arbitrarily_large m' hm' n
    exact ⟨d,hd,P,hP,he⟩
  choose dims hd P hP he using hex
  refine ⟨dims,fun n => (Nat.zero_le n).trans_lt (hd n),?_,P,?_,?_⟩
  · apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    exact hn.trans (hd n).le
  · intro n i
    exact ⟨(hP n i).1,(hP n i).2⟩
  · intro i j
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨n,hn⟩ := eventually_atTop.mp
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε))
    refine ⟨n,fun k hk => ?_⟩
    have htrace : (normalizedTrace (P k i*P k j)).re=matrixMoments (P k) i j := by
      simp [normalizedTrace,matrixMoments,Complex.div_natCast_re]
    rw [htrace,Real.dist_eq,abs_sub_comm]
    exact (he k i j).trans (hn k hk)

end SynchronousBinary
