import SynchronousBinary.Tsirelson.Embedding

/-! §17. Entrywise conjugation on tracial matrix ultraproducts.
The construction preserves multiplication and adjoints but conjugates
the trace. No basis in the image of a cut projection is needed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

namespace SynchronousBinary.Tsirelson.Orientation
open Filter MatrixAnalysis Matrix WithLp
open scoped Topology Matrix.Norms.L2Operator ComplexConjugate

variable {n : ℕ}

def bar : CMatrix n →+* CMatrix n := (starRingEnd ℂ).mapMatrix

theorem bar_apply (X : CMatrix n) (i j : Fin n) : bar X i j = star (X i j) := rfl
theorem bar_star (X : CMatrix n) : bar (star X) = star (bar X) := by
  apply Matrix.ext
  intro i j
  rfl

def barVec (x : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  toLp 2 (fun i => star (x i))

theorem barVec_norm (x : EuclideanSpace ℂ (Fin n)) : ‖barVec x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [EuclideanSpace.norm_sq_eq,barVec]

theorem bar_norm (X : CMatrix n) : matrixOpNorm (bar X) ≤ matrixOpNorm X := by
  unfold matrixOpNorm
  rw [Matrix.cstar_norm_def,Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  have he : Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (bar X) x = barVec (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) X (barVec x)) := by
    apply PiLp.ext; intro i
    change ((bar X) *ᵥ x.ofLp) i = star ((X *ᵥ (barVec x).ofLp) i)
    simp [Matrix.mulVec,dotProduct,bar_apply,barVec,star_sum,star_mul,mul_comm]
  rw [he,barVec_norm,← barVec_norm x]
  exact ContinuousLinearMap.le_opNorm _ _

theorem bar_hs (X : CMatrix n) : hsNorm (bar X) = hsNorm X := by
  simp only [hsNorm_eq_sqrt_entries,bar_apply,norm_star]

theorem bar_tr (X : CMatrix n) : normalizedTrace (bar X) = star (normalizedTrace X) := by
  simp [normalizedTrace,Matrix.trace,Matrix.diag,bar_apply,star_sum,star_div₀]

variable (d : ℕ → ℕ) (U : Ultrafilter ℕ)

def barSeq (X : BoundedMatrixSequence d) : BoundedMatrixSequence d :=
  ⟨fun i => bar (X.val i),by
    obtain ⟨K,hK,h⟩ := BoundedMatrixSequence.bound d X
    exact ⟨K,hK,fun i => (bar_norm _).trans (h i)⟩⟩

abbrev MQ := MatrixTracialQuotient d (U : Filter ℕ)

def cj : MQ d U → MQ d U :=
  Quotient.lift (fun X => matrixQuotientMk d (U : Filter ℕ) (barSeq d X)) (by
    intro X Y h
    have hq : matrixQuotientMk d (U : Filter ℕ) X = matrixQuotientMk d (U : Filter ℕ) Y :=
      Quotient.sound h
    apply (matrixQuotientMk_eq_iff d (U : Filter ℕ) _ _).mpr
    change Tendsto (fun i => hsNorm (bar (X.val i) - bar (Y.val i))) _ _
    simpa only [← map_sub,bar_hs] using (matrixQuotientMk_eq_iff d (U : Filter ℕ) X Y).mp hq)

theorem cj_mul (x y : MQ d U) : cj d U (x*y) = cj d U x * cj d U y := by
  obtain ⟨X,rfl⟩ := matrixQuotientMk_surjective d (U : Filter ℕ) x
  obtain ⟨Y,rfl⟩ := matrixQuotientMk_surjective d (U : Filter ℕ) y
  rw [←map_mul]
  have he : barSeq d (X*Y) = barSeq d X * barSeq d Y :=
    Subtype.ext (funext fun i => map_mul bar (X.val i) (Y.val i))
  change matrixQuotientMk d (U : Filter ℕ) (barSeq d (X*Y)) = _
  rw [he,map_mul]
  rfl

theorem cj_star (x : MQ d U) : cj d U (star x) = star (cj d U x) := by
  obtain ⟨X,rfl⟩ := matrixQuotientMk_surjective d (U : Filter ℕ) x
  rw [matrixQuotientMk_star]
  have he : barSeq d (star X) = star (barSeq d X) :=
    Subtype.ext (funext fun i => bar_star (X.val i))
  change matrixQuotientMk d (U : Filter ℕ) (barSeq d (star X)) = _
  rw [he,←matrixQuotientMk_star]
  rfl

theorem cj_trace (hd : ∀ i, 0 < d i) (x : MQ d U) :
    matrixUltratrace d hd U (cj d U x) = star (matrixUltratrace d hd U x) := by
  obtain ⟨X,rfl⟩ := matrixQuotientMk_surjective d (U : Filter ℕ) x
  apply tendsto_nhds_unique (matrixSequenceUltratrace_tendsto d hd U (barSeq d X))
  apply (matrixSequenceUltratrace_tendsto d hd U X).star.congr'
  exact Eventually.of_forall fun i => (bar_tr (X.val i)).symm

end SynchronousBinary.Tsirelson.Orientation
