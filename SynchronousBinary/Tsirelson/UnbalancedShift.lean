import SynchronousBinary.Tsirelson.UnbalancedKernel
import Mathlib.LinearAlgebra.Prod

/-! Section 3.3. Comparison with a larger quotient. -/
noncomputable section
open Module
namespace SynchronousBinary.Tsirelson.FourSubspaces

variable {V W Y : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]

omit [FiniteDimensional ℂ W] [FiniteDimensional ℂ Y] in
/-- The dimension increase on refining a quotient is the rank on the old kernel. -/
theorem refined_rank (π : V →ₗ[ℂ] W) (N : V →ₗ[ℂ] Y) (A : Submodule ℂ V) :
    finrank ℂ (A.map (π.prod N)) = finrank ℂ (A.map π) +
      finrank ℂ ((A ⊓ LinearMap.ker π : Submodule ℂ V).map N) := by
  have h := map_rank_add_intersection (π.prod N) A
  rw [LinearMap.ker_prod, ← inf_assoc] at h
  have h1 := map_rank_add_intersection π A
  have h2 := map_rank_add_intersection N (A ⊓ LinearMap.ker π)
  omega

omit [FiniteDimensional ℂ W] [FiniteDimensional ℂ Y] in
theorem refined_range (π : V →ₗ[ℂ] W) (N : V →ₗ[ℂ] Y) (hπ : Function.Surjective π) :
    finrank ℂ (LinearMap.range (π.prod N)) = finrank ℂ W +
      finrank ℂ ((LinearMap.ker π).map N) := by
  have h := refined_rank π N ⊤
  rw [Submodule.map_top, Submodule.map_top, LinearMap.range_eq_top.mpr hπ,
    finrank_top, top_inf_eq] at h
  exact h

/-- The image of the i-th subspace intersected with the old kernel, considered
as a subspace of the gain in the refined quotient. -/
def gainSubspace (π : V →ₗ[ℂ] W) (N : V →ₗ[ℂ] Y) (A : Submodule ℂ V) :
    Submodule ℂ ((LinearMap.ker π).map N) :=
  (((A ⊓ LinearMap.ker π : Submodule ℂ V).map N)).comap ((LinearMap.ker π).map N).subtype

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ Y] in
theorem gainSubspace_rank (π : V →ₗ[ℂ] W) (N : V →ₗ[ℂ] Y) (A : Submodule ℂ V) :
    finrank ℂ (gainSubspace π N A) =
      finrank ℂ ((A ⊓ LinearMap.ker π : Submodule ℂ V).map N) :=
  (Submodule.comapSubtypeEquivOfLe (Submodule.map_mono (f := N)
    (inf_le_right : A ⊓ LinearMap.ker π ≤ LinearMap.ker π))).finrank_eq

omit [FiniteDimensional ℂ W] [FiniteDimensional ℂ Y] in
theorem refined_slope (π : V →ₗ[ℂ] W) (N : V →ₗ[ℂ] Y) (hπ : Function.Surjective π)
    (U : Fin 4 → Submodule ℂ V)
    (hm : (∑ i, finrank ℂ ((U i).map π)) * finrank ℂ (LinearMap.range (π.prod N)) ≤
      (∑ i, finrank ℂ ((U i).map (π.prod N))) * finrank ℂ W) :
    (∑ i, finrank ℂ ((U i).map π)) * finrank ℂ ((LinearMap.ker π).map N) ≤
      (∑ i, finrank ℂ (gainSubspace π N (U i))) * finrank ℂ W := by
  simp_rw [refined_rank π N] at hm
  rw [refined_range π N hπ, Finset.sum_add_distrib, Nat.mul_add, Nat.add_mul] at hm
  simp_rw [gainSubspace_rank]
  exact Nat.le_of_add_le_add_left hm

/-- The coordinates of the map N in Section 3.3. -/
def testMap (π : V →ₗ[ℂ] W) (P : Fin 4 → V →ₗ[ℂ] V) : V →ₗ[ℂ] (Fin 4 → W) :=
  LinearMap.pi (fun i => π.comp (P i))

omit [FiniteDimensional ℂ V] in
/-- Equation (3.7) turns a system map to the gain into an element of
the kernel of (3.8). Injectivity then forces every coordinate to vanish. -/
theorem testMap_no_hom {a : Fin 6 → ℝ} {D : ℕ}
    (hk : kernelCondition a D) (hd : finrank ℂ W ≤ D)
    (π : V →ₗ[ℂ] W) (P : Fin 4 → V →ₗ[ℂ] V) (U : Fin 4 → Submodule ℂ V)
    (hU : ∀ i v, P i v ∈ U i)
    (hP : ∀ i, ∀ v ∈ U i, P i v = v)
    (hcomm : ∀ i, ∀ v ∈ U i, (∑ j, ((FourGraded.sixWeights a i j : ℝ) : ℂ) • P j v) ∈ U i)
    (hX : Stable (fun i => (U i).map π))
    (hs : ∑ i, finrank ℂ ((U i).map π) < 2 * finrank ℂ W)
    (σ : Equiv.Perm (Fin 4))
    (G : W →ₗ[ℂ] ((LinearMap.ker π).map (testMap π P)))
    (hG : ∀ i, ∀ v ∈ (U (σ i)).map π, G v ∈ gainSubspace π (testMap π P) (U i)) :
    G = 0 := by
  let F (i : Fin 4) : W →ₗ[ℂ] W :=
    (LinearMap.proj i).comp (((LinearMap.ker π).map (testMap π P)).subtype.comp G)
  have hF : ∀ i, ∀ v ∈ (U (σ i)).map π,
      ∃ y ∈ U i, π y = 0 ∧ ∀ j, F j v = π (P j y) := by
    intro i v hv
    obtain ⟨y, hy, heq⟩ := hG i v hv
    exact ⟨y, hy.1, hy.2, fun j => (congrFun heq j).symm⟩
  have hz : ∀ i v, F i v = 0 := by
    apply hk hd (fun i => (U i).map π) hX hs σ F
    · intro i v
      obtain ⟨y, _, hy⟩ := (G v).property
      exact ⟨P i y, hU i y, congrFun hy i⟩
    · intro i v hv
      obtain ⟨y, hy, hy0, heq⟩ := hF i v hv
      rw [heq, hP i y hy, hy0]
    · intro i v hv
      obtain ⟨y, hy, _, heq⟩ := hF i v hv
      refine ⟨_, hcomm i y hy, ?_⟩
      simp only [map_sum, map_smul, heq]
  ext v i
  exact hz i v

end SynchronousBinary.Tsirelson.FourSubspaces
