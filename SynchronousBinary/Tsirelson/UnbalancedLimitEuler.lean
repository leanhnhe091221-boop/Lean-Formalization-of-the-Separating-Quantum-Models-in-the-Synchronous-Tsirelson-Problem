import SynchronousBinary.Tsirelson.UnbalancedStable
import Mathlib.Algebra.Group.Fin.Basic

/-! Section 3.3, inequality (3.6). Average over the four rotations to
obtain a nonzero map of systems from a relabeling of the stable quotient. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.FourSubspaces
open Module

private theorem average_lt (d t : ℕ) (r u : Fin 4 → ℕ)
    (hu : ∀ i, u i ≤ t) (ht : 0 < t) (hs : ∑ i, r i < 2 * d)
    (hm : (∑ i, r i) * t ≤ (∑ i, u i) * d) :
    ∃ j : Fin 4, (∑ i, r (i + j) * (t - u i)) < d * t := by
  by_contra! hall
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hall j)
  have hsum (i : Fin 4) : (∑ j, r (i + j)) = ∑ j, r j := Equiv.sum_comp (Equiv.addLeft i) r
  rw [Finset.sum_comm] at h
  simp_rw [← Finset.sum_mul, hsum, ← Finset.mul_sum] at h
  have hm' : ((∑ i, r i : ℕ) : ℤ) * t ≤ ((∑ i, u i : ℕ) : ℤ) * d := by exact_mod_cast hm
  have hs' : ((∑ i, r i : ℕ) : ℤ) < 2 * (d : ℤ) := by exact_mod_cast hs
  have ht' : (0 : ℤ) < t := by exact_mod_cast ht
  have h' : (4 : ℤ) * (d * t) ≤ ((∑ i, r i : ℕ) : ℤ) * ((4 : ℤ) * t - (∑ i, u i : ℕ)) := by
    have hnat : 4 * (d * t) ≤ (∑ i, r i) * ∑ i, (t - u i) := by simpa [mul_assoc] using h
    have he : ((4 * (d * t) : ℕ) : ℤ) ≤
        ((∑ i, r i : ℕ) : ℤ) * ((∑ i, (t - u i) : ℕ) : ℤ) := by exact_mod_cast hnat
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, Nat.cast_sub (hu _),
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] using he
  have hp := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hs'.ne)) ht'
  have h₁ := mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg d)
  have h₂ := mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg (∑ i, r i))
  linarith only [hp, h₁, h₂]

/-- The positive average Euler form gives a nonzero Hom for a cyclic shift. -/
theorem cyclic_shift_hom {W Y : Type*}
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    (X : Fin 4 → Submodule ℂ W) (U : Fin 4 → Submodule ℂ Y)
    (ht : 0 < finrank ℂ Y) (hs : ∑ i, finrank ℂ (X i) < 2 * finrank ℂ W)
    (hm : (∑ i, finrank ℂ (X i)) * finrank ℂ Y ≤
      (∑ i, finrank ℂ (U i)) * finrank ℂ W) :
    ∃ (j : Fin 4) (G : W →ₗ[ℂ] Y), G ≠ 0 ∧ ∀ i, ∀ v ∈ X (i+j), G v ∈ U i := by
  obtain ⟨j, hj⟩ := average_lt _ _ (fun i => finrank ℂ (X i)) (fun i => finrank ℂ (U i))
    (fun i => (U i).finrank_le) ht hs hm
  let Z (i : Fin 4) := X (i + j)
  have hlt : finrank ℂ (∀ i, Z i →ₗ[ℂ] (Y ⧸ U i)) < finrank ℂ (W →ₗ[ℂ] Y) := by
    rw [restriction_target, Module.finrank_linearMap]
    exact hj
  obtain ⟨G, hG, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := restriction Z U) hlt)
  exact ⟨j, G, hn, ker_restriction_iff.mp hG⟩

theorem shift_hom {W Y : Type*}
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    (X : Fin 4 → Submodule ℂ W) (U : Fin 4 → Submodule ℂ Y)
    (ht : 0 < finrank ℂ Y) (hs : ∑ i, finrank ℂ (X i) < 2 * finrank ℂ W)
    (hm : (∑ i, finrank ℂ (X i)) * finrank ℂ Y ≤
      (∑ i, finrank ℂ (U i)) * finrank ℂ W) :
    ∃ (σ : Equiv.Perm (Fin 4)) (G : W →ₗ[ℂ] Y),
      G ≠ 0 ∧ ∀ i, ∀ v ∈ X (σ i), G v ∈ U i := by
  obtain ⟨j, G, hn, hg⟩ := cyclic_shift_hom X U ht hs hm
  exact ⟨Equiv.addRight j, G, hn, hg⟩

end SynchronousBinary.Tsirelson.FourSubspaces
