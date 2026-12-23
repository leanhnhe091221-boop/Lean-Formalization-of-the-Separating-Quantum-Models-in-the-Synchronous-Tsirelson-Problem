import SynchronousBinary.Four.Exact.Systems

/-!
# The Euler form and rigidity of stable systems

The rank argument for Lemma 4.2 works for every permutation of the four
labels. Integrality and a strict bound by -1 from below replace the parity
case split for the mixed Euler form.
-/
noncomputable section
namespace SynchronousBinary.FourExact
open Module LinearMap

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

abbrev Obstructions (U : System V) (Z : System W) :=
  (i : Fin 4) → (U i →ₗ[ℂ] W ⧸ Z i)

/-- The map (4.2) testing whether a linear map preserves the four subspaces. -/
def boundary (U : System V) (Z : System W) :
    (V →ₗ[ℂ] W) →ₗ[ℂ] Obstructions U Z where
  toFun f i := (Z i).mkQ.comp (f.domRestrict (U i))
  map_add' f g := by ext i x; simp
  map_smul' a f := by ext i x; simp

lemma boundary_apply (U : System V) (Z : System W) (f : V →ₗ[ℂ] W)
    (i : Fin 4) (x : U i) :
    boundary U Z f i x = (Z i).mkQ (f x) := rfl

lemma mem_ker_boundary {U : System V} {Z : System W} {f : V →ₗ[ℂ] W} :
    f ∈ ker (boundary U Z) ↔ Preserves U Z f := by
  rw [mem_ker, preserves_iff]
  constructor
  · intro h i x hx
    rw [← Submodule.Quotient.mk_eq_zero (Z i)]
    change boundary U Z f i ⟨x,hx⟩ = 0
    rw [h]
    rfl
  · intro h
    ext i x
    exact (Submodule.Quotient.mk_eq_zero (Z i)).mpr (h i x x.property)

def euler (U : System V) (Z : System W) : ℝ :=
  dimC (V →ₗ[ℂ] W) - dimC (Obstructions U Z)

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

lemma dimC_quot (Y : Submodule ℂ V) : dimC (V ⧸ Y) = dimC V - dimC Y := by
  rw [eq_sub_iff_add_eq]
  unfold dimC
  exact_mod_cast Y.finrank_quotient_add_finrank

omit [FiniteDimensional ℂ W] in
lemma dimC_hom : dimC (V →ₗ[ℂ] W) = dimC V * dimC W := by
  simp [dimC, finrank_linearMap]

lemma dimC_obstructions (U : System V) (Z : System W) :
    dimC (Obstructions U Z) = ∑ i, dimC (U i) * (dimC W - dimC (Z i)) := by
  calc
    _ = ∑ i, dimC (U i →ₗ[ℂ] W ⧸ Z i) := by
      unfold dimC Obstructions
      rw [finrank_pi_fintype, Nat.cast_sum]
    _ = _ := by simp_rw [dimC_hom, dimC_quot]

lemma euler_formula (U : System V) (Z : System W) :
    euler U Z = dimC V * dimC W - ∑ i, dimC (U i) * (dimC W - dimC (Z i)) := by
  rw [euler, dimC_hom, dimC_obstructions]

/-- The dimension estimate (4.3) and its equality criterion. -/
theorem euler_le (U : System V) (Z : System W) :
    euler U Z ≤ dimC (ker (boundary U Z)) := by
  unfold euler
  linarith [dimC_rank_nullity (boundary U Z), dimC_le (range (boundary U Z))]

theorem euler_eq_iff_surjective (U : System V) (Z : System W) :
    euler U Z = dimC (ker (boundary U Z)) ↔ Function.Surjective (boundary U Z) := by
  rw [← range_eq_top, euler]
  have h := dimC_rank_nullity (boundary U Z)
  constructor
  · intro he
    apply eq_of_dimC le_top
    rw [dimC_top]
    linarith
  · intro he
    rw [he, dimC_top] at h
    linarith

lemma exists_map_of_euler_pos {U : System V} {Z : System W} (h : 0 < euler U Z) :
    ∃ f : V →ₗ[ℂ] W, Preserves U Z f ∧ f ≠ 0 := by
  have hp := h.trans_le (euler_le U Z)
  have hn : ker (boundary U Z) ≠ ⊥ := by
    intro he
    rw [he, dimC_bot] at hp
    exact (lt_irrefl _) hp
  obtain ⟨f,hf,hne⟩ := (Submodule.ne_bot_iff _).mp hn
  exact ⟨f,mem_ker_boundary.mp hf,hne⟩

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
lemma inverse_mem {U : System V} {Z : System W} {e : V ≃ₗ[ℂ] W}
    (he : ∀ i, (U i).map e.toLinearMap = Z i) (i : Fin 4) {z : W} (hz : z ∈ Z i) :
    e.symm z ∈ U i := by
  rw [← he i] at hz
  obtain ⟨x,hx,rfl⟩ := hz
  simpa using hx

/-- Schur's bound, also for two different systems. -/
lemma Stable.hom_le_one {U : System V} {Z : System W}
    (hU : Stable U) (hZ : Stable Z) (hd : dimC V = dimC W) (hs : slope U = slope Z) :
    dimC (ker (boundary U Z)) ≤ 1 := by
  by_cases hk : ker (boundary U Z) = ⊥
  · rw [hk, dimC_bot]; exact zero_le_one
  obtain ⟨f,hf,hne⟩ := (Submodule.ne_bot_iff _).mp hk
  obtain ⟨hb,hmap⟩ := hU.iso_of_nonzero hZ hd hs (mem_ker_boundary.mp hf) hne
  let e := LinearEquiv.ofBijective f hb
  have he : ∀ i, (U i).map e.toLinearMap = Z i := hmap
  have hle : ker (boundary U Z) ≤ Submodule.span ℂ {f} := by
    intro g hg
    have hg' := mem_ker_boundary.mp hg
    have hp : Preserves U U (e.symm.toLinearMap.comp g) :=
      preserves_iff.mpr fun i _ hx => inverse_mem he i (hg'.apply i hx)
    obtain ⟨c,hc⟩ := hU.scalar hp
    apply Submodule.mem_span_singleton.mpr
    refine ⟨c, ?_⟩
    ext x
    have h := LinearMap.congr_fun hc x
    change e.symm (g x) = c • x at h
    change c • e x = g x
    rw [← map_smul, ← h, e.apply_symm_apply]
  exact (dimC_mono hle).trans (by simp [dimC, finrank_span_singleton hne])

lemma euler_self (U : System V) :
    euler U U = ∑ i, (dimC (U i) - dimC V / 2) ^ 2 := by
  rw [euler_formula]
  simp [Fin.sum_univ_succ]
  ring

lemma Stable.root {U : System V} (h : Stable U) (hs : slope U < 2) :
    (∑ i, (dimC (U i) - dimC V / 2) ^ 2) = 1 := by
  rw [← euler_self]
  have hp : 0 < euler U U := by
    rw [euler_self]
    apply Finset.sum_pos' (fun i _ => sq_nonneg _)
    by_contra! hn
    have he (i : Fin 4) : dimC (U i) = dimC V / 2 := by
      apply sub_eq_zero.mp
      exact sq_eq_zero_iff.mp (le_antisymm (hn i (Finset.mem_univ i)) (sq_nonneg _))
    have hm : mass U = 2 * dimC V := by
      simp [mass, he]
      ring
    exact (not_lt_of_ge (le_of_eq hm.symm)) ((div_lt_iff₀ h.pos).mp hs)
  have hu := (euler_le U U).trans (h.hom_le_one h rfl rfl)
  apply le_antisymm hu
  unfold euler dimC at hp ⊢
  have hn : finrank ℂ (Obstructions U U) < finrank ℂ (V →ₗ[ℂ] V) := by
    exact_mod_cast sub_pos.mp hp
  rw [le_sub_iff_add_le, add_comm]
  exact_mod_cast Nat.succ_le_of_lt hn

lemma Stable.euler_self_eq {U : System V} (h : Stable U) (hs : slope U < 2) :
    euler U U = 1 := (euler_self U).trans (h.root hs)

lemma euler_of_dimensions (U : System V) (Z : System W)
    (hd : dimC V = dimC W) (hr : ∀ i, dimC (U i) = dimC (Z i)) :
    euler U Z = euler U U := by simp_rw [euler_formula, ← hd, ← hr]

/-- Uniqueness in Lemma 4.2, over possibly different ambient spaces. -/
theorem Stable.unique {U : System V} {Z : System W}
    (hU : Stable U) (hZ : Stable Z) (hs : slope U < 2) (hd : dimC V = dimC W)
    (hr : ∀ i, dimC (U i) = dimC (Z i)) :
    ∃ e : V ≃ₗ[ℂ] W, ∀ i, (U i).map e.toLinearMap = Z i := by
  have hp : 0 < euler U Z := by
    rw [euler_of_dimensions U Z hd hr, hU.euler_self_eq hs]
    exact zero_lt_one
  have he : slope U = slope Z := by simp_rw [slope, mass, hd, hr]
  obtain ⟨f,hf,hne⟩ := exists_map_of_euler_pos hp
  obtain ⟨hb,hm⟩ := hU.iso_of_nonzero hZ hd he hf hne
  exact ⟨LinearEquiv.ofBijective f hb, hm⟩

omit [FiniteDimensional ℂ V] in
lemma mass_perm (U : System V) (σ : Equiv.Perm (Fin 4)) :
    mass (U ∘ σ) = mass U := Equiv.sum_comp σ (fun i => dimC (U i))

omit [FiniteDimensional ℂ V] in
lemma slope_perm (U : System V) (σ : Equiv.Perm (Fin 4)) :
    slope (U ∘ σ) = slope U := by rw [slope, mass_perm, slope]

omit [FiniteDimensional ℂ V] in
lemma Stable.perm {U : System V} (h : Stable U) (σ : Equiv.Perm (Fin 4)) :
    Stable (U ∘ σ) := by
  refine ⟨h.pos, fun Y h₀ h₁ => ?_⟩
  have he : weight (U ∘ σ) Y = weight U Y :=
    Equiv.sum_comp σ (fun i => dimC (U i ⊓ Y : Submodule ℂ V))
  rw [he, slope_perm]
  exact h.lt Y h₀ h₁

/-- Positivity of the square of the sum of the two centered dimension
vectors rules out the only possible negative integral Euler value. -/
lemma Stable.euler_nonneg {U Z : System V} (hU : Stable U) (hZ : Stable Z)
    (hs : slope U < 2) (he : slope Z = slope U) : 0 ≤ euler U Z := by
  have hsz := he.trans_lt hs
  have hp : 0 < ∑ i, (dimC (U i) + dimC (Z i) - dimC V)^2 := by
    apply Finset.sum_pos' (fun _ _ => sq_nonneg _)
    by_contra! hn
    have heq (i : Fin 4) : dimC (U i) + dimC (Z i) = dimC V := by
      apply sub_eq_zero.mp
      exact sq_eq_zero_iff.mp (le_antisymm (hn i (Finset.mem_univ i)) (sq_nonneg _))
    have hm : mass U + mass Z = 4 * dimC V := by
      rw [mass, mass, ← Finset.sum_add_distrib]
      simp [heq]
    linarith [(div_lt_iff₀ hU.pos).mp hs, (div_lt_iff₀ hU.pos).mp hsz]
  have hm : mass U = mass Z := by rw [← slope_mul U hU.pos, ← slope_mul Z hZ.pos, he]
  have hh : -1 < euler U Z := by
    have hr := hU.root hs
    have hr' := hZ.root hsz
    rw [euler_formula]
    simp [mass, Fin.sum_univ_succ] at hr hr' hp hm ⊢
    nlinarith only [hr, hr', hp, congrArg (· * dimC V) hm]
  unfold euler dimC at hh ⊢
  have hk : finrank ℂ (Obstructions U Z) < finrank ℂ (V →ₗ[ℂ] V) + 1 := by
    rw [← Nat.cast_lt (α := ℝ)]
    push_cast
    linarith
  exact sub_nonneg.mpr (Nat.cast_le.mpr (Nat.le_of_lt_succ hk))

/-- Lemma 4.2, surjectivity. The assertion holds for any relabeling. -/
theorem Stable.boundary_surjective {U : System V} (hU : Stable U) (hs : slope U < 2)
    (σ : Equiv.Perm (Fin 4)) : Function.Surjective (boundary U (U ∘ σ)) := by
  let Z := U ∘ σ
  have hZ : Stable Z := hU.perm σ
  have he : slope Z = slope U := slope_perm U σ
  apply (euler_eq_iff_surjective U Z).mp
  apply le_antisymm (euler_le U Z)
  by_cases hk : ker (boundary U Z) = ⊥
  · rw [hk, dimC_bot]
    exact hU.euler_nonneg hZ hs he
  obtain ⟨f,hf,hne⟩ := (Submodule.ne_bot_iff _).mp hk
  obtain ⟨hb,hm⟩ := hU.iso_of_nonzero hZ rfl he.symm (mem_ker_boundary.mp hf) hne
  have hr (i) : dimC (U i) = dimC (Z i) := by
    rw [← hm, dimC_map_inj hb.1]
  rw [euler_of_dimensions U Z rfl hr, hU.euler_self_eq hs]
  exact hU.hom_le_one hZ rfl he.symm

end SynchronousBinary.FourExact
