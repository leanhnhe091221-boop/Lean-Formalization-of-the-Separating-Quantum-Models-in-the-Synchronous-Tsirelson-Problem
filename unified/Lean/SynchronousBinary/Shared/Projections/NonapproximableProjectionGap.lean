import SynchronousBinary.Shared.Projections.NonapproximableProjectionFamily

/-! The positive, dimension-independent error required by the paper's
finite nonapproximable projection-family lemma. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary
open scoped ComplexOrder

theorem nonapproximable_uniform_entry_gap {ι : Type*} (m : Moments ι)
    (hn : ¬MatrixApproximable m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (d : ℕ), 0 < d →
      ∀ E : ι → Matrix (Fin d) (Fin d) ℂ, (∀ i, IsMatrixProjection (E i)) →
        ∃ i j, ε ≤ |m i j - matrixMoments E i j| := by
  classical
  unfold MatrixApproximable at hn
  push_neg at hn
  obtain ⟨ε, hε, hgap⟩ := hn
  refine ⟨ε, hε, ?_⟩
  intro d hd E hE
  exact hgap _ ⟨d, hd, E, hE, rfl⟩

theorem exists_finite_projection_uniform_gap :
    ∃ h : ℕ, 0 < h ∧ ∃ (m : Moments (Fin h)) (r : NormalTracialRealization m),
      ∃ ε : ℝ, 0 < ε ∧ ∀ (d : ℕ), 0 < d →
        ∀ E : Fin h → Matrix (Fin d) (Fin d) ℂ, (∀ i, IsMatrixProjection (E i)) →
          ∃ i j, ε ≤ ‖r.trace (r.projections i * r.projections j) -
            Matrix.trace (E i * E j) / (d : ℂ)‖ := by
  obtain ⟨h, hh, m, ⟨r⟩, hn⟩ := exists_nonapproximable_finite_normal_family
  obtain ⟨ε, hε, hgap⟩ := nonapproximable_uniform_entry_gap m hn
  refine ⟨h, hh, m, r, ε, hε, ?_⟩
  intro d hd E hE
  obtain ⟨i, j, hij⟩ := hgap d hd E hE
  refine ⟨i, j, hij.trans ?_⟩
  have he : (r.trace (r.projections i * r.projections j) -
      Matrix.trace (E i * E j) / (d : ℂ)).re = m i j - matrixMoments E i j := by
    rw [Complex.sub_re, Complex.div_natCast_re, ← r.moments i j]
    rfl
  rw [← he]
  exact Complex.abs_re_le_norm _

end SynchronousBinary
