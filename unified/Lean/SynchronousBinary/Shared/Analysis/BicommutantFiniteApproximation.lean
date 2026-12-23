import SynchronousBinary.Matrix.Estimates.HilbertMatrixAlgebra
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Simultaneous finite-vector approximation by a unital star algebra.
The orbit projection on a finite Hilbert sum has entries in its commutant. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Bicommutant
open HilbertMatrix
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype I] [DecidableEq I]

lemma diagonal_apply (a : H →L[ℂ] H) (v : Space I H) (i : I) : diagonal a v i=a (v i) := by
  rw [diagonal,ofMatrix_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Matrix.diagonal_apply,Ne.symm hji]
  · simp

lemma diagonal_star (a : H →L[ℂ] H) : diagonal (star a)=(star (diagonal a) : Space I H →L[ℂ] Space I H) := by
  apply entry_injective
  funext i j
  simp only [diagonal,entry_ofMatrix,entry_star,Matrix.diagonal_apply]
  split_ifs <;> simp_all

def orbitMap (A : StarSubalgebra ℂ (H →L[ℂ] H)) (v : Space I H) : A →ₗ[ℂ] Space I H where
  toFun a := diagonal a.val v
  map_add' a b := by ext i; simp [diagonal_apply]
  map_smul' c a := by ext i; simp [diagonal_apply]

def orbitSpace (A : StarSubalgebra ℂ (H →L[ℂ] H)) (v : Space I H) : Submodule ℂ (Space I H) :=
  (orbitMap A v).range.topologicalClosure

instance orbitSpace_hasOrthogonalProjection (A : StarSubalgebra ℂ (H →L[ℂ] H)) (v : Space I H) :
    (orbitSpace A v).HasOrthogonalProjection := by
  unfold orbitSpace
  infer_instance

lemma orbitSpace_invariant (A : StarSubalgebra ℂ (H →L[ℂ] H)) (v : Space I H) (a : A) :
    orbitSpace A v ∈ Module.End.invtSubmodule (diagonal a.val).toLinearMap := by
  apply Submodule.topologicalClosure_mem_invtSubmodule
  rw [Module.End.mem_invtSubmodule]
  rintro y ⟨b,rfl⟩
  refine ⟨a*b,?_⟩
  ext i
  simp [orbitMap,diagonal_apply]

lemma orbitProjection_commute (A : StarSubalgebra ℂ (H →L[ℂ] H)) (v : Space I H) (a : A) :
    Commute (orbitSpace A v).starProjection (diagonal a.val) := by
  apply (ContinuousLinearMap.IsIdempotentElem.commute_iff
    (isStarProjection_starProjection (U := orbitSpace A v)).isIdempotentElem).mpr
  rw [Submodule.range_starProjection,Submodule.ker_starProjection]
  refine ⟨orbitSpace_invariant A v a,?_⟩
  apply ContinuousLinearMap.orthogonal_mem_invtSubmodule
  rw [← ContinuousLinearMap.star_eq_adjoint, ← diagonal_star]
  exact orbitSpace_invariant A v (star a)

theorem finite_vector_approximation (A : StarSubalgebra ℂ (H →L[ℂ] H)) (T : H →L[ℂ] H)
    (hT : T∈Set.centralizer (Set.centralizer (A : Set (H →L[ℂ] H))))
    (v : Space I H) (ε : ℝ) (hε : 0<ε) :
    ∃ a : A, ∀ i, ‖a.val (v i)-T (v i)‖<ε := by
  let E : Space I H →L[ℂ] Space I H := (orbitSpace A v).starProjection
  have hentry (i j : I) : entry E i j ∈ Set.centralizer (A : Set (H →L[ℂ] H)) := by
    intro a ha
    have h := congrArg (fun X => entry X i j) (orbitProjection_commute A v ⟨a,ha⟩).eq
    simpa only [entry_mul_diagonal,entry_diagonal_mul] using h.symm
  have hcomm : E*diagonal T=diagonal T*E := by
    apply entry_injective
    funext i j
    rw [entry_mul_diagonal,entry_diagonal_mul]
    exact hT _ (hentry i j)
  have hv : v∈orbitSpace A v := by
    apply Submodule.le_topologicalClosure
    refine ⟨1,?_⟩
    ext i
    simp [orbitMap,diagonal_apply]
  have hEv : E v=v := Submodule.starProjection_eq_self_iff.mpr hv
  have hTv : diagonal T v∈orbitSpace A v := by
    apply Submodule.starProjection_eq_self_iff.mp
    have h := congrArg (fun F : Space I H →L[ℂ] Space I H => F v) hcomm
    change E (diagonal T v)=diagonal T (E v) at h
    rw [hEv] at h
    exact h
  change diagonal T v∈closure ((orbitMap A v).range : Set (Space I H)) at hTv
  obtain ⟨y,⟨a,rfl⟩,ha⟩ := Metric.mem_closure_iff.mp hTv ε hε
  rw [dist_comm,dist_eq_norm] at ha
  refine ⟨a,fun i => ?_⟩
  have hi := PiLp.norm_apply_le ((orbitMap A v) a-diagonal T v) i
  exact (show ‖a.val (v i)-T (v i)‖≤‖(orbitMap A v) a-diagonal T v‖ by
    simpa only [orbitMap,LinearMap.coe_mk,AddHom.coe_mk,WithLp.ofLp_sub,Pi.sub_apply,diagonal_apply] using hi).trans_lt ha

end SynchronousBinary.Bicommutant
