import SynchronousBinary.Shared.Analysis.SolutionProjectionGroupModel
import SynchronousBinary.Shared.Analysis.SigmaMatrixQuotientObstruction
import SynchronousBinary.Matrix.Ultraproducts.MatrixUltraproductMomentCharacterization
import SynchronousBinary.Shared.Traces.VonNeumannCStarOrder

/-! A concrete finite family without matrix approximation, obtained from
the verified numbered solution group rather than an assumed separation. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace SynchronousBinary.SolutionProjection
open MatrixAnalysis Filter
open scoped ComplexOrder

def regularProjectionMoments {R C : Type*} (S : SparseSystem R C) : Moments (Index R C) :=
  fun i j => (inner ℂ (state S) ((leftFamily S i * leftFamily S j) (state S))).re

theorem regular_moments_not_matrixApproximable {R C : Type*} [Fintype R] [Fintype C]
    (S : SparseSystem R C) (hJ : SolutionGroup.J S ≠ 1)
    (hkill : ∀ (dims : ℕ → ℕ), (∀ n, 0 < dims n) →
      ∀ φ : SolutionGroup.GroupOf S →*
        unitary (MatrixTracialQuotient dims (hyperfilter ℕ : Filter ℕ)),
        φ (SolutionGroup.J S) = 1) :
    ¬MatrixApproximable (regularProjectionMoments S) := by
  intro ha
  obtain ⟨dims, hd, N, τ, F, Q, hτ, htr, hfaith, _, _, hQ, hm⟩ :=
    (matrixApproximable_iff_normal_matrix_ultraproduct _).mp ha
  obtain ⟨φ, hφ⟩ := representation_of_pair_moments S hJ τ hτ htr hfaith Q hQ hm
  let f : N.toStarSubalgebra →⋆* MatrixTracialQuotient dims (hyperfilter ℕ : Filter ℕ) :=
    { toFun := F.symm
      map_one' := map_one F.symm
      map_mul' := map_mul F.symm
      map_star' := map_star F.symm }
  let g := Unitary.map f
  have hg : Function.Injective g := Unitary.map_injective F.symm.injective
  have h := hkill dims hd (g.toMonoidHom.comp φ)
  have hφ1 : φ (SolutionGroup.J S) = 1 := hg (h.trans (map_one g).symm)
  have hc := congrArg (fun u : unitary N.toStarSubalgebra => τ u.val) (hφ1.symm.trans hφ)
  change τ 1 = τ (-1) at hc
  rw [map_neg, hτ] at hc
  norm_num at hc

theorem sigma_moments_not_matrixApproximable :
    ¬MatrixApproximable (regularProjectionMoments Construction.numberedSystem) :=
  regular_moments_not_matrixApproximable Construction.numberedSystem
    Construction.J_sigma_ne_one Construction.sigma_matrix_J_eq_one

end SynchronousBinary.SolutionProjection

namespace SynchronousBinary
open SolutionProjection TracialWords
open scoped ComplexOrder

theorem exists_nonapproximable_finite_normal_family :
    ∃ h : ℕ, 0 < h ∧ ∃ m : Moments (Fin h),
      Nonempty (NormalTracialRealization m) ∧ ¬MatrixApproximable m := by
  classical
  let S := Construction.numberedSystem
  let I := Index (Fin 1417152) (Fin 1889684)
  let h := Fintype.card I
  have hh : 0 < h := Fintype.card_pos_iff.mpr ⟨Sum.inl ⟨0, by decide⟩⟩
  let e : Fin h ≃ I := (Fintype.equivFin I).symm
  let m : Moments (Fin h) := fun i j => regularProjectionMoments S (e i) (e j)
  obtain ⟨r⟩ := finite_realization S Construction.J_sigma_ne_one
  let P (i : Fin h) := r.projections (e i)
  have he : (fun i j => (r.trace (P i * P j)).re) = m := by
    funext i j
    have ht := congrArg Complex.re (r.moments [e i, e j])
    simpa only [P, m, regularProjectionMoments, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one] using ht
  obtain ⟨r', _⟩ := cstar_normal_tracial_realization r.trace r.normalized r.cyclic P
    (fun i => r.isProjection (e i))
  rw [he] at r'
  refine ⟨h, hh, m, ⟨r'⟩, ?_⟩
  intro ha
  have ha' := matrixApproximable_reindex _ ha e.symm
  apply sigma_moments_not_matrixApproximable
  simpa only [m, e.apply_symm_apply] using ha'

end SynchronousBinary
