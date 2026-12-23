import SynchronousBinary.Six.Pencils.SixPencilObstruction

/-! The finite spectra of the two positive residues give weighted projections at
one site each. A zero spectral value is encoded by a zero projection of positive
weight; this keeps the strict weight hypothesis and does not create a fake atom. -/
noncomputable section
namespace SynchronousBinary.Six
open scoped ComplexOrder
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem finite_positive_residue (a : A) (ha : 0 ≤ a) (hs : (spectrum ℝ a).Finite) :
    ∃ (n : ℕ) (w : Fin n → ℝ) (P : Fin n → A), (∀ i, 0 < w i) ∧
      (∀ i, IsStarProjection (P i)) ∧ (∑ i, w i • P i) = a := by
  classical
  let S := spectrum ℝ a
  let : Fintype S := hs.fintype
  let F := cfcHom (R := ℝ) ha.isSelfAdjoint
  let e (s : S) : C(S,ℝ) := ⟨fun t => if s=t then 1 else 0, continuous_of_discreteTopology⟩
  have he (s : S) : IsStarProjection (e s) := by
    constructor
    · change e s * e s = e s
      ext t; by_cases h : s=t <;> simp [e,h]
    · ext t; simp
  let w (s : S) : ℝ := if s.val = 0 then 1 else s.val
  let P (s : S) : A := if s.val = 0 then 0 else F (e s)
  have hw (s : S) : 0 < w s := by
    obtain h | h := (spectrum_nonneg_of_nonneg ha s.property).eq_or_lt
    · simp [w, h.symm]
    · simp [w, h.ne', h]
  have hP (s : S) : IsStarProjection (P s) := by
    by_cases h : s.val=0
    · simp [P,h]
    · simpa [P,h] using (he s).map F
  have hh (s : S) : w s • P s = F (s.val • e s) := by
    rw [map_smul]; by_cases h : s.val=0 <;> simp [w,P,h]
  have id' : (∑ s : S, s.val • e s) = (ContinuousMap.id ℝ).restrict S := by
    ext r
    simp [e, ContinuousMap.sum_apply, smul_eq_mul, mul_ite]
  have sum : (∑ s, w s • P s) = a := by simp only [hh, ← map_sum, id']; exact cfcHom_id ..
  let g := (Fintype.equivFin S).symm
  exact ⟨Fintype.card S, w ∘ g, P ∘ g, fun i => hw _, fun i => hP _, (g.sum_comp (fun s => w s • P s)).trans sum⟩

end SynchronousBinary.Six
