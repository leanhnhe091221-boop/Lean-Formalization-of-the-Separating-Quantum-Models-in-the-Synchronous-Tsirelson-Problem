import SynchronousBinary.Shared.Correlations.Binary

namespace SynchronousBinary
variable {ι κ : Type*}

theorem matrixRealizable_reindex (m : Moments ι) (h : MatrixRealizable m)
    (f : κ → ι) : MatrixRealizable (fun i j => m (f i) (f j)) := by
  obtain ⟨d, hd, P, hP, rfl⟩ := h
  exact ⟨d, hd, fun i => P (f i), fun i => hP (f i), rfl⟩

theorem matrixApproximable_reindex (m : Moments ι) (h : MatrixApproximable m)
    (f : κ → ι) : MatrixApproximable (fun i j => m (f i) (f j)) := by
  intro ε hε
  obtain ⟨m', hm', he⟩ := h ε hε
  exact ⟨fun i j => m' (f i) (f j), matrixRealizable_reindex m' hm' f,
    fun i j => he (f i) (f j)⟩

theorem matrixRealizable_approximable (m : Moments ι) (h : MatrixRealizable m) :
    MatrixApproximable m := by
  intro ε hε
  exact ⟨m, h, by simpa using fun (_ _ : ι) => hε⟩

/-- Restriction to a section recovers the original matrix moments. This is
the duplication argument in the introduction, at the moment level. -/
theorem matrixApproximable_retract (m : Moments ι) (f : κ → ι) (g : ι → κ)
    (hfg : ∀ i, f (g i) = i) :
    MatrixApproximable (fun i j => m (f i) (f j)) ↔ MatrixApproximable m := by
  constructor
  · intro h
    simpa only [hfg] using matrixApproximable_reindex _ h g
  · intro h
    exact matrixApproximable_reindex m h f

theorem binaryTable_approximation_iff (m : Moments ι) :
    MatrixApproximable m ↔
      ∀ ε : ℝ, 0 < ε → ∃ m' : Moments ι, MatrixRealizable m' ∧
        ∀ i j a b, |binaryTable m i j a b - binaryTable m' i j a b| < ε := by
  constructor
  · intro h ε hε
    obtain ⟨m', hm', he⟩ := h (ε/4) (by linarith)
    refine ⟨m', hm', ?_⟩
    intro i j a b
    have hb := binaryTable_error m m' (ε/4) (by linarith)
      (fun i j => (he i j).le) i j a b
    linarith
  · intro h ε hε
    obtain ⟨m', hm', he⟩ := h ε hε
    exact ⟨m', hm', fun i j => he i j true true⟩

end SynchronousBinary
