import SynchronousBinary.Four.Exact.Euler

/-!
# The dimension vectors in the proof of Lemma 4.2

The parity classification and the Euler formula below supplement the
parity-free proof of surjectivity in `Euler`.
-/
noncomputable section
namespace SynchronousBinary.FourExact
open Module LinearMap
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {U : System V}

/-- For dimension 2k exactly one range has dimension k-1, all others k. -/
theorem Stable.even_profile (hu : Stable U) (hs : slope U < 2) {k : ℕ}
    (hd : finrank ℂ V = 2 * k) :
    ∃ i, finrank ℂ (U i) + 1 = k ∧ ∀ j, j ≠ i → finrank ℂ (U j) = k := by
  have hd' : dimC V = 2 * (k : ℝ) := by rw [dimC, hd]; push_cast; rfl
  have hm := (div_lt_iff₀ hu.pos).mp hs
  rw [hd', mass] at hm
  have hl : ∃ i, dimC (U i) < (k : ℝ) := by
    by_contra! hn
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hn i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at h
    linarith
  obtain ⟨i,hi⟩ := hl
  have hik : dimC (U i) + 1 ≤ (k : ℝ) := by
    unfold dimC at hi ⊢
    exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.mp hi)
  have h := hu.root hs
  rw [hd', mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
  have hn (j) (_ : j ∈ Finset.univ) := sq_nonneg (dimC (U j) - k)
  have hle := Finset.single_le_sum hn (Finset.mem_univ i)
  rw [h] at hle
  have he : dimC (U i) + 1 = (k : ℝ) := by nlinarith
  refine ⟨i, by unfold dimC at he; exact_mod_cast he, ?_⟩
  intro j hji
  have hsum := Finset.add_le_sum hn (Finset.mem_univ j) (Finset.mem_univ i) hji
  rw [h] at hsum
  have hj : dimC (U j) = (k : ℝ) := by nlinarith
  exact Nat.cast_injective (R := ℝ) hj

/-- For dimension 2k+1 all four dimensions lie in {k,k+1}, with at most
one occurrence of the larger value. -/
theorem Stable.odd_profile (hu : Stable U) (hs : slope U < 2) {k : ℕ}
    (hd : finrank ℂ V = 2 * k + 1) :
    (∀ i, finrank ℂ (U i) = k ∨ finrank ℂ (U i) = k + 1) ∧
    (∀ i j, finrank ℂ (U i) = k + 1 → finrank ℂ (U j) = k + 1 → i = j) := by
  have hd' : dimC V = 2 * (k : ℝ) + 1 := by rw [dimC, hd]; push_cast; rfl
  have hl (i) (_ : i ∈ Finset.univ) :
      (1 : ℝ) / 4 ≤ (dimC (U i) - dimC V / 2)^2 := by
    rcases le_or_gt (finrank ℂ (U i)) k with hi | hi
    · have h : dimC (U i) ≤ (k : ℝ) := Nat.cast_le.mpr hi
      nlinarith [hd']
    · have h : (k : ℝ) + 1 ≤ dimC (U i) := by
        unfold dimC
        exact_mod_cast Nat.succ_le_of_lt hi
      nlinarith [hd']
  have hsum : (∑ _i : Fin 4, (1 : ℝ) / 4) =
      ∑ i, (dimC (U i) - dimC V / 2)^2 := by rw [hu.root hs]; norm_num
  have hall (i) : dimC (U i) = (k : ℝ) ∨ dimC (U i) = (k : ℝ) + 1 := by
    have he := (Finset.sum_eq_sum_iff_of_le hl).mp hsum i (Finset.mem_univ i)
    have h : (dimC (U i) - dimC V / 2)^2 = (1 / 2 : ℝ)^2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
    · right; linarith
    · left; linarith
  constructor
  · intro i
    have h := hall i
    unfold dimC at h
    exact_mod_cast h
  intro i j hi hj
  by_contra hij
  have hn (t) (_ : t ∈ Finset.univ) : 0 ≤ dimC (U t) - (k : ℝ) := by
    rcases hall t with h | h <;> linarith
  have he := Finset.add_le_sum hn (Finset.mem_univ i) (Finset.mem_univ j) hij
  have hm := (div_lt_iff₀ hu.pos).mp hs
  rw [mass] at hm
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at he
  have hi' : dimC (U i) = (k : ℝ) + 1 := by rw [dimC, hi, Nat.cast_add, Nat.cast_one]
  have hj' : dimC (U j) = (k : ℝ) + 1 := by rw [dimC, hj, Nat.cast_add, Nat.cast_one]
  linarith

/-- The Euler form against a permutation is one minus half the squared
distance between the two ordered dimension vectors. -/
theorem Stable.euler_perm_formula (hu : Stable U) (hs : slope U < 2)
    (σ : Equiv.Perm (Fin 4)) :
    euler U (U ∘ σ) = 1 - (∑ i, (dimC (U i) - dimC (U (σ i)))^2) / 2 := by
  have h₁ := hu.root hs
  have h₂ := (hu.perm σ).root ((slope_perm U σ).trans_lt hs)
  have he := congrArg (· * dimC V) (mass_perm U σ)
  rw [euler_formula]
  simp only [mass, Function.comp_apply, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty] at h₁ h₂ he ⊢
  nlinarith only [h₁,h₂,he]

theorem Stable.euler_perm (hu : Stable U) (hs : slope U < 2) (σ : Equiv.Perm (Fin 4)) :
    euler U (U ∘ σ) = if ∀ i, finrank ℂ (U i) = finrank ℂ (U (σ i)) then 1 else 0 := by
  split
  · rename_i hr
    rw [euler_of_dimensions U (U ∘ σ) rfl
      (fun i => congrArg Nat.cast (hr i)), hu.euler_self_eq hs]
  · rename_i hn
    rw [(euler_eq_iff_surjective _ _).mpr (hu.boundary_surjective hs σ)]
    suffices h : ker (boundary U (U ∘ σ)) = ⊥ by rw [h,dimC_bot]
    by_contra h
    obtain ⟨f,hf,hne⟩ := (Submodule.ne_bot_iff _).mp h
    obtain ⟨hb,hm⟩ := hu.iso_of_nonzero (hu.perm σ) rfl (slope_perm U σ).symm
      (mem_ker_boundary.mp hf) hne
    apply hn
    intro i
    apply Nat.cast_injective (R := ℝ)
    change dimC (U i) = dimC ((U ∘ σ) i)
    rw [← hm, dimC_map_inj hb.1]

/-- All three assertions in Lemma 4.2. Uniqueness may compare two
different ambient spaces. Surjectivity holds for all permutations. -/
theorem stable_four_subspaces {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (hu : Stable U) (hs : slope U < 2) :
    (∑ i, (dimC (U i) - dimC V / 2)^2) = 1 ∧
    (∀ Z : System W, Stable Z → dimC V = dimC W → (∀ i, dimC (U i) = dimC (Z i)) →
      ∃ e : V ≃ₗ[ℂ] W, ∀ i, (U i).map e.toLinearMap = Z i) ∧
    (∀ σ : Equiv.Perm (Fin 4), Function.Surjective (boundary U (U ∘ σ))) :=
  ⟨hu.root hs, fun _ hz => hu.unique hz hs, hu.boundary_surjective hs⟩

end SynchronousBinary.FourExact
