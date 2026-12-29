import SynchronousBinary.Tsirelson.UnbalancedKernel
import Mathlib.Topology.Baire.CompleteMetrizable

/-! Proposition 3.3. Reducing the common genericity requirement to the finitely many
dimension vectors and permutations that occur under a fixed dimension bound. -/
set_option autoImplicit false
open Module
namespace SynchronousBinary.Tsirelson.FourSubspaces

/-- The kernel test for a single ordered system of four subspaces. -/
def kernelAt {V : Type} [AddCommGroup V] [Module ℂ V]
    (X : Fin 4 → Submodule ℂ V) (σ : Equiv.Perm (Fin 4)) (a : Fin 6 → ℝ) : Prop :=
  ∀ (F : Fin 4 → V →ₗ[ℂ] V),
    (∀ i v, F i v ∈ X i) →
    (∀ i, ∀ v ∈ X (σ i), F i v = 0) →
    (∀ i, ∀ v ∈ X (σ i), (∑ j, ((FourGraded.sixWeights a i j : ℝ) : ℂ) • F j v) ∈ X i) →
    ∀ i v, F i v = 0

/-- The simultaneous image, annihilation and weighted-sum conditions are invariant
under transport of the ordered subspaces by a linear isomorphism. -/
theorem kernelAt.transport {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {X : Fin 4 → Submodule ℂ V}
    {Z : Fin 4 → Submodule ℂ W} {σ : Equiv.Perm (Fin 4)} {a : Fin 6 → ℝ}
    (hk : kernelAt X σ a) (e : V ≃ₗ[ℂ] W) (he : ∀ i, (X i).map e.toLinearMap = Z i) :
    kernelAt Z σ a := by
  intro F hi hz hs i w
  have forward (j) (v : V) (hv : v ∈ X j) : e v ∈ Z j := by
    rw [← he j]
    exact ⟨v, hv, rfl⟩
  have backward (j) (z : W) (hz : z ∈ Z j) : e.symm z ∈ X j := by
    rw [← he j] at hz
    obtain ⟨v, hv, rfl⟩ := hz
    change e.symm (e v) ∈ X j
    rw [LinearEquiv.symm_apply_apply]
    exact hv
  let G (j : Fin 4) := e.symm.toLinearMap.comp ((F j).comp e.toLinearMap)
  have hG : ∀ j v, G j v = 0 := by
    apply hk G
    · exact fun j v => backward j _ (hi j (e v))
    · intro j v hv
      change e.symm (F j (e v)) = 0
      rw [hz j _ (forward _ _ hv), map_zero]
    · intro j v hv
      simpa only [G, LinearMap.comp_apply, LinearEquiv.coe_coe, map_sum, map_smul]
        using backward j _ (hs j _ (forward _ _ hv))
  have hw : e.symm (F i (e (e.symm w))) = 0 := hG i (e.symm w)
  simpa only [LinearEquiv.apply_symm_apply, map_zero] using congrArg e hw

/-- A dimension bound leaves only finitely many possible rank profiles. By
Lemma 3.2 one representative per realized profile suffices. -/
theorem generic_kernel_of_fixed (D : ℕ)
    (h : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      ∀ X : Fin 4 → Submodule ℂ V, Stable X →
        (∑ i, finrank ℂ (X i)) < 2 * finrank ℂ V → ∀ σ : Equiv.Perm (Fin 4),
        ∃ S : Set (Fin 6 → ℝ), IsOpen S ∧ Dense S ∧ ∀ a ∈ S, kernelAt X σ a) :
    ∃ Ω : Set (Fin 6 → ℝ), IsOpen Ω ∧ Dense Ω ∧ ∀ a ∈ Ω, kernelCondition a D := by
  classical
  let P := Fin (D + 1) × (Fin 4 → Fin (D + 1)) × Equiv.Perm (Fin 4)
  have fixed (p : P) :
      ∃ S : Set (Fin 6 → ℝ), IsOpen S ∧ Dense S ∧ ∀ a ∈ S,
        ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
        ∀ X : Fin 4 → Submodule ℂ V, Stable X →
          (∑ i, finrank ℂ (X i)) < 2 * finrank ℂ V →
          finrank ℂ V = p.1.val → (∀ i, finrank ℂ (X i) = (p.2.1 i).val) →
          kernelAt X p.2.2 a := by
    by_cases hex : ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
        (_ : FiniteDimensional ℂ V) (X : Fin 4 → Submodule ℂ V),
        Stable X ∧ (∑ i, finrank ℂ (X i)) < 2 * finrank ℂ V ∧
        finrank ℂ V = p.1.val ∧ ∀ i, finrank ℂ (X i) = (p.2.1 i).val
    · obtain ⟨V, _, _, _, X, hX, hs, hd, hr⟩ := hex
      obtain ⟨S, ho, hde, hk⟩ := h X hX hs p.2.2
      refine ⟨S, ho, hde, ?_⟩
      intro a ha W _ _ _ Z hZ _ hd' hr'
      obtain ⟨e, he⟩ := exists_iso hX hZ hs (hd.trans hd'.symm)
        (fun i => (hr i).trans (hr' i).symm)
      exact (hk a ha).transport e he
    · refine ⟨Set.univ, isOpen_univ, dense_univ, ?_⟩
      intro a _ V _ _ _ X hX hs hd hr
      exact (hex ⟨V, inferInstance, inferInstance, inferInstance, X, hX, hs, hd, hr⟩).elim
  choose S ho hd hk using fixed
  refine ⟨⋂ p, S p, isOpen_iInter_of_finite ho, dense_iInter_of_isOpen ho hd, ?_⟩
  intro a ha V _ _ _ hV X hX hs σ
  let p : P := (⟨finrank ℂ V, Nat.lt_succ_of_le hV⟩,
    (fun i => ⟨finrank ℂ (X i), Nat.lt_succ_of_le ((X i).finrank_le.trans hV)⟩), σ)
  exact hk p a (Set.mem_iInter.mp ha p) X hX hs rfl (fun _ => rfl)

end SynchronousBinary.Tsirelson.FourSubspaces
