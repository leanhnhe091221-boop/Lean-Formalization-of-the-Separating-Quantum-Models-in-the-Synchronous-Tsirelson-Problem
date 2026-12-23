import SynchronousBinary.Four.Exact.Generic
import SynchronousBinary.Four.Exact.Average

/-!
# Stability of stationary projections (Proposition 4.3)

The argument only needs idempotence. Self-adjointness will enter when
we split maximizing tuples into orthogonal summands in Section 4.3.
-/
noncomputable section
namespace SynchronousBinary.FourExact
open Module LinearMap FourGraded

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def ranges (P : Fin 4 → End ℂ V) : System V := fun i => range (P i)

def Invariant (P : Fin 4 → End ℂ V) (Y : Submodule ℂ V) : Prop :=
  ∀ i x, x ∈ Y → P i x ∈ Y

def Irreducible (P : Fin 4 → End ℂ V) : Prop :=
  ∀ Y : Submodule ℂ V, Invariant P Y → Y = ⊥ ∨ Y = ⊤

def Stationary (P : Fin 4 → End ℂ V) (a : Fin 6 → ℝ) : Prop :=
  ∀ i, Commute (P i) (weighted (complexWeights a) P i)

/-- Extension of the test N from Y to the whole space. -/
def kernelTest (P : Fin 4 → End ℂ V) (Y : Submodule ℂ V) :
    V →ₗ[ℂ] (Fin 4 → V ⧸ Y) :=
  LinearMap.pi fun j => Y.mkQ.comp (P j)

lemma kernelTest_apply (P : Fin 4 → End ℂ V) (Y : Submodule ℂ V) (y : V) (i : Fin 4) :
    kernelTest P Y y i = Y.mkQ (P i y) := rfl

lemma fixed_in_range {p : End ℂ V} (hp : IsIdempotentElem p) {y : V} (hy : y ∈ range p) :
    p y = y := by
  obtain ⟨x,rfl⟩ := hy
  exact LinearMap.congr_fun hp.eq x

lemma Stationary.maps_range {P : Fin 4 → End ℂ V} {a : Fin 6 → ℝ} (h : Stationary P a)
    (i : Fin 4) {y : V} (hy : y ∈ ranges P i) :
    weighted (complexWeights a) P i y ∈ ranges P i := by
  obtain ⟨x,rfl⟩ := hy
  exact ⟨weighted (complexWeights a) P i x, LinearMap.congr_fun (h i).eq x⟩

/-- The component identities (4.7). -/
lemma kernelTest_components {P : Fin 4 → End ℂ V} {a : Fin 6 → ℝ}
    (hp : ∀ i, IsIdempotentElem (P i)) (h : Stationary P a) (Y : Submodule ℂ V)
    (i : Fin 4) {y : V} (hy : y ∈ ranges P i) (hY : y ∈ Y) :
    kernelTest P Y y i = 0 ∧
      (∑ j, sixWeights (complexWeights a) i j • kernelTest P Y y j) ∈
        quotient (ranges P) Y i := by
  constructor
  · rw [kernelTest_apply, fixed_in_range (hp i) hy]
    exact (Submodule.Quotient.mk_eq_zero Y).mpr hY
  · refine ⟨_, h.maps_range i hy, ?_⟩
    rw [weighted_apply, map_sum]
    simp only [map_smul, kernelTest_apply]

lemma component_vanishing {P : Fin 4 → End ℂ V} {a : Fin 6 → ℝ}
    (hp : ∀ i, IsIdempotentElem (P i)) (h : Stationary P a)
    {Y : Submodule ℂ V} {σ : Equiv.Perm (Fin 4)}
    (hg : Good (complexWeights a) (quotient (ranges P) Y) (quotient (ranges P) Y ∘ σ))
    (G : (V ⧸ Y) →ₗ[ℂ] (Y.map (kernelTest P Y)))
    (hG : Preserves (quotient (ranges P) Y ∘ σ)
      (testSystem (ranges P) Y (kernelTest P Y)) G) : G = 0 := by
  let F (j : Fin 4) : End ℂ (V ⧸ Y) :=
    (LinearMap.proj j).comp ((Y.map (kernelTest P Y)).subtype.comp G)
  have hF (i) (x) : F i x = (G x).val i := rfl
  have he : F = 0 := by
    apply hg.vanish
    · intro j x
      obtain ⟨y,_,hy⟩ := (G x).property
      rw [hF, ← hy]
      exact ⟨P j y, ⟨y,rfl⟩, rfl⟩
    · intro j x hx
      obtain ⟨y,⟨hy,hY⟩,heq⟩ := mem_testSystem.mp (hG.apply j hx)
      rw [hF, ← heq]
      exact (kernelTest_components hp h Y j hy hY).1
    · intro i x hx
      obtain ⟨y,⟨hy,hY⟩,heq⟩ := mem_testSystem.mp (hG.apply i hx)
      simp_rw [hF, ← heq]
      exact (kernelTest_components hp h Y i hy hY).2
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext i
  exact LinearMap.congr_fun (congrFun he i) x

variable [FiniteDimensional ℂ V]

theorem Minimum.invariant {P : Fin 4 → End ℂ V} {a : Fin 6 → ℝ}
    {Y : Submodule ℂ V} (hm : Minimum (ranges P) Y) (hp : ∀ i, IsIdempotentElem (P i))
    (h : Stationary P a) (hs : slope (quotient (ranges P) Y) < 2)
    {D : ℕ} (hd : finrank ℂ V ≤ D) (ha : a ∈ omegaSet D) : Invariant P Y := by
  have hz : Y.map (kernelTest P Y) = ⊥ := by
    by_contra hn
    obtain ⟨σ,G,hG,hne⟩ := hm.exists_shift_map hs (kernelTest P Y) hn
    have hg := good_of_mem_omegaSet ha ((quotient_finrank_le Y).trans hd) hm.stable hs σ
    exact hne (component_vanishing hp h hg G hG)
  intro i y hy
  have he : kernelTest P Y y ∈ Y.map (kernelTest P Y) := Submodule.mem_map_of_mem hy
  rw [hz, Submodule.mem_bot] at he
  exact (Submodule.Quotient.mk_eq_zero Y).mp (congrFun he i)

/-- Proposition 4.3 for any finite-dimensional complex vector space. -/
theorem stationary_stable {P : Fin 4 → End ℂ V} {a : Fin 6 → ℝ} {D : ℕ}
    (ha : a ∈ omegaSet D) (hd : finrank ℂ V ≤ D)
    (hp : ∀ i, IsIdempotentElem (P i)) (hir : Irreducible P) (h : Stationary P a)
    (hlt : mass (ranges P) < 2 * dimC V) :
    Stable (ranges P) ∧ (∑ i, (dimC (range (P i)) - dimC V / 2)^2) = 1 := by
  have hv : 0 < dimC V := by linarith [mass_nonneg (ranges P)]
  have hs : slope (ranges P) < 2 := (div_lt_iff₀ hv).mpr hlt
  obtain ⟨Y,hm⟩ := exists_minimum (ranges P) hv
  have hi := hm.invariant hp h ((hm.slope_le hv).trans_lt hs) hd ha
  have he := (hir _ hi).resolve_right hm.proper
  have hinj : Function.Injective Y.mkQ := ker_eq_bot.mp (Y.ker_mkQ.trans he)
  let e := LinearEquiv.ofBijective Y.mkQ ⟨hinj,Y.mkQ_surjective⟩
  have hu : Stable (ranges P) := hm.stable.of_equiv e.symm
    (fun _ => (Submodule.map_symm_eq_iff e).mpr rfl)
  exact ⟨hu, hu.root hs⟩

theorem stationary_stable_of_independent {P : Fin 4 → End ℂ V} {a : Fin 6 → ℝ}
    (ha : AlgebraicIndependent ℚ a) (hp : ∀ i, IsIdempotentElem (P i))
    (hir : Irreducible P) (h : Stationary P a)
    (hlt : mass (ranges P) < 2 * dimC V) :
    Stable (ranges P) ∧ (∑ i, (dimC (range (P i)) - dimC V / 2)^2) = 1 :=
  stationary_stable (independent_mem_omegaSet _ ha) le_rfl hp hir h hlt

end SynchronousBinary.FourExact
