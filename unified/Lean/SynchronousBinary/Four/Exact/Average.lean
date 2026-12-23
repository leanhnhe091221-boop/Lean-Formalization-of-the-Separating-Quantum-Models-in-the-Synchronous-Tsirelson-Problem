import SynchronousBinary.Four.Exact.Minimum

/-!
# The kernel test and the cyclic average (4.6)

For an arbitrary test map N, restrict to the kernel Y of a smallest
minimum-slope quotient and take the images of the four intersections.
-/
noncomputable section
namespace SynchronousBinary.FourExact
open Module LinearMap
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The four subspaces Tᵢ in T = N(Y), with N defined on the ambient space. -/
def testSystem (U : System V) (Y : Submodule ℂ V) (N : V →ₗ[ℂ] W) : System (Y.map N) :=
  fun i => ((U i ⊓ Y : Submodule ℂ V).map N).comap (Y.map N).subtype

lemma mem_testSystem {U : System V} {Y : Submodule ℂ V} {N : V →ₗ[ℂ] W}
    {i : Fin 4} {x : Y.map N} :
    x ∈ testSystem U Y N i ↔ ∃ y, (y ∈ U i ∧ y ∈ Y) ∧ N y = x.val := Iff.rfl

lemma dimC_testSystem (U : System V) (Y : Submodule ℂ V) (N : V →ₗ[ℂ] W) (i) :
    dimC (testSystem U Y N i) = dimC ((U i ⊓ Y : Submodule ℂ V).map N) := by
  have h : (U i ⊓ Y : Submodule ℂ V).map N ≤ Y.map N := Submodule.map_mono inf_le_right
  rw [← dimC_map_inj (Y.map N).subtype_injective, testSystem,
    Submodule.map_comap_subtype, inf_of_le_right h]

variable [FiniteDimensional ℂ V]

lemma mass_testSystem (U : System V) (Y : Submodule ℂ V) (N : V →ₗ[ℂ] W) :
    mass (testSystem U Y N) + weight U (Y ⊓ ker N) = weight U Y := by
  rw [mass, weight, weight, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [dimC_testSystem, ← inf_assoc]
  exact dimC_map_add_inf _ N

theorem Minimum.test_bound {U : System V} {Y : Submodule ℂ V} (h : Minimum U Y)
    (N : V →ₗ[ℂ] W) :
    slope (quotient U Y) * dimC (Y.map N) ≤ mass (testSystem U Y N) := by
  let Z := Y ⊓ ker N
  have hz : Z ≠ ⊤ := fun he => h.proper (top_unique (he ▸ (show Z ≤ Y from inf_le_left)))
  have hl := h.least _ hz
  change slope (quotient U Y) ≤ mass (quotient U Z) / dimC (V ⧸ Z) at hl
  rw [le_div_iff₀ (quotient_pos hz), quotient_mass,
    dimC_quot, mul_sub] at hl
  have he := slope_mul (quotient U Y) (quotient_pos h.proper)
  rw [quotient_mass, dimC_quot, mul_sub] at he
  have ht : mass (testSystem U Y N) + weight U Z = weight U Y := mass_testSystem U Y N
  have hd : dimC (Y.map N) + dimC Z = dimC Y := dimC_map_add_inf _ _
  rw [← hd, mul_add] at he
  linarith

variable [FiniteDimensional ℂ W]

lemma sum_euler_shifts (X : System V) (T : System W) :
    (∑ k : Fin 4, euler (X ∘ Equiv.addRight k) T) =
      4 * (dimC V * dimC W) - mass X * (4 * dimC W - mass T) := by
  have ha (i : Fin 4) :
      ∑ k : Fin 4, dimC ((X ∘ Equiv.addRight k) i) = mass X :=
    Equiv.sum_comp (Equiv.addLeft i) (fun j => dimC (X j))
  simp_rw [euler_formula]
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ha]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  simp [mass, mul_assoc]

/-- The strict lower bound of (4.6), written without division by four. -/
theorem average_positive (X : System V) (T : System W) (hx : 0 < dimC V) (ht : 0 < dimC W)
    (hs : slope X < 2) (hb : slope X * dimC W ≤ mass T) :
    0 < (∑ k : Fin 4, euler (X ∘ Equiv.addRight k) T) := by
  rw [sum_euler_shifts]
  calc
    0 < dimC V * dimC W * (2 - slope X)^2 :=
      mul_pos (mul_pos hx ht) (sq_pos_of_pos (sub_pos.mpr hs))
    _ = 4 * (dimC V * dimC W) - mass X * (4 * dimC W - slope X * dimC W) := by
      rw [← slope_mul X hx]; ring
    _ ≤ _ := sub_le_sub_left
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hb _) (mass_nonneg X)) _

/-- A nonzero test gives a nonzero morphism from a cyclic shift. -/
theorem Minimum.exists_shift_map {U : System V} {Y : Submodule ℂ V} (h : Minimum U Y)
    (hs : slope (quotient U Y) < 2) (N : V →ₗ[ℂ] W) (hn : Y.map N ≠ ⊥) :
    ∃ (σ : Equiv.Perm (Fin 4)) (G : (V ⧸ Y) →ₗ[ℂ] (Y.map N)),
      Preserves (quotient U Y ∘ σ) (testSystem U Y N) G ∧ G ≠ 0 := by
  have hp := average_positive (quotient U Y) (testSystem U Y N)
    (quotient_pos h.proper) (dimC_pos hn) hs (h.test_bound N)
  have hex : ∃ k : Fin 4, 0 < euler (quotient U Y ∘ Equiv.addRight k) (testSystem U Y N) := by
    by_contra! hle
    exact hp.not_ge (Finset.sum_nonpos (fun k _ => hle k))
  obtain ⟨k,hk⟩ := hex
  exact ⟨Equiv.addRight k, exists_map_of_euler_pos hk⟩

end SynchronousBinary.FourExact
