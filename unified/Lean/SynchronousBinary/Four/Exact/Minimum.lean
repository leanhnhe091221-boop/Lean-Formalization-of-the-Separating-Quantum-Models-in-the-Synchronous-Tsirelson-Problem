import SynchronousBinary.Four.Exact.Euler

/-!
# A smallest quotient of minimum slope

All minimizations are over submodules of the original space. This avoids
putting quotients with different carriers in a single collection.
-/
noncomputable section
namespace SynchronousBinary.FourExact
open Module LinearMap

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def quotient (U : System V) (Y : Submodule ℂ V) : System (V ⧸ Y) := imageSystem U Y.mkQ

structure Minimum (U : System V) (Y : Submodule ℂ V) : Prop where
  proper : Y ≠ ⊤
  least : ∀ Z : Submodule ℂ V, Z ≠ ⊤ → slope (quotient U Y) ≤ slope (quotient U Z)
  strict : ∀ Z : Submodule ℂ V, Z ≠ ⊤ → dimC (V ⧸ Z) < dimC (V ⧸ Y) →
    slope (quotient U Y) < slope (quotient U Z)

variable [FiniteDimensional ℂ V]

lemma quotient_pos {Y : Submodule ℂ V} (hy : Y ≠ ⊤) : 0 < dimC (V ⧸ Y) := by
  rw [dimC_quot]
  exact sub_pos.mpr (dimC_lt hy)

lemma quotient_mass (U : System V) (Y : Submodule ℂ V) :
    mass (quotient U Y) = mass U - weight U Y := by
  rw [eq_sub_iff_add_eq]
  simpa only [Submodule.ker_mkQ, quotient] using mass_image_add U Y.mkQ

lemma quotient_slope (U : System V) (Y : Submodule ℂ V) :
    slope (quotient U Y) = (mass U - weight U Y) / (dimC V - dimC Y) := by
  rw [slope, quotient_mass, dimC_quot]

/-- Stability is equivalent to the strict quotient inequalities. -/
theorem stable_iff_quotient {U : System V} (hp : 0 < dimC V) :
    Stable U ↔ ∀ Y : Submodule ℂ V, Y ≠ ⊥ → Y ≠ ⊤ → slope U < slope (quotient U Y) := by
  constructor
  · intro hu Y h₀ h₁
    rw [quotient_slope, lt_div_iff₀ (sub_pos.mpr (dimC_lt h₁)), mul_sub, slope_mul U hp]
    exact sub_lt_sub_left (hu.lt Y h₀ h₁) _
  · intro h
    refine ⟨hp, fun Y h₀ h₁ => ?_⟩
    have hh := h Y h₀ h₁
    rw [quotient_slope, lt_div_iff₀ (sub_pos.mpr (dimC_lt h₁)), mul_sub, slope_mul U hp] at hh
    linarith

lemma quotient_finrank_le (Y : Submodule ℂ V) : finrank ℂ (V ⧸ Y) ≤ finrank ℂ V :=
  (Nat.le_add_right _ _).trans_eq Y.finrank_quotient_add_finrank

private lemma slopes_finite (U : System V) :
    (Set.range (fun Y => slope (quotient U Y))).Finite := by
  let m := finrank ℂ V
  let s := Set.Iic (4*m) ×ˢ Set.Iic m
  have hs : s.Finite := (Set.finite_Iic _).prod (Set.finite_Iic _)
  apply (hs.image (fun p : ℕ × ℕ => (p.1 : ℝ) / p.2)).subset
  rintro _ ⟨Y,rfl⟩
  let d := finrank ℂ (V ⧸ Y)
  let r := fun i => finrank ℂ (quotient U Y i)
  have hd : d ≤ m := quotient_finrank_le Y
  have hr : ∑ i, r i ≤ 4*m := by
    simpa using Finset.sum_le_card_nsmul Finset.univ r m
      (fun i _ => (quotient U Y i).finrank_le.trans hd)
  refine ⟨(∑ i, r i, d), ⟨hr,hd⟩, ?_⟩
  simp only [slope, mass, dimC, Nat.cast_sum, r, d]

omit [FiniteDimensional ℂ V] in
lemma bot_proper (hp : 0 < dimC V) : (⊥ : Submodule ℂ V) ≠ ⊤ := by
  intro he
  have h := dimC_bot (V := V)
  rw [he, dimC_top] at h
  exact hp.ne' h

theorem exists_minimum (U : System V) (hp : 0 < dimC V) : ∃ Y, Minimum U Y := by
  classical
  let s := (fun Y => slope (quotient U Y)) '' {Y : Submodule ℂ V | Y ≠ ⊤}
  have hf : s.Finite := (slopes_finite U).subset (Set.image_subset_range _ _)
  have hn : s.Nonempty := ⟨_, ⊥, bot_proper hp, rfl⟩
  obtain ⟨t,⟨Y,hy,he⟩,ht⟩ := Set.exists_min_image s id hf hn
  let p := fun n : ℕ => ∃ Z : Submodule ℂ V, Z ≠ ⊤ ∧ slope (quotient U Z) = t ∧
    finrank ℂ (V ⧸ Z) = n
  have h : ∃ n, p n := ⟨_,Y,hy,he,rfl⟩
  obtain ⟨Z,hz,heZ,hr⟩ := Nat.find_spec h
  refine ⟨Z,hz,?_,?_⟩
  · intro A ha
    rw [heZ]
    exact ht _ ⟨A,ha,rfl⟩
  · intro A ha hlt
    rw [heZ]
    apply lt_of_le_of_ne (ht _ ⟨A,ha,rfl⟩)
    intro heA
    have hle : finrank ℂ (V ⧸ Z) ≤ finrank ℂ (V ⧸ A) := by
      rw [hr]
      exact Nat.find_min' h ⟨A,ha,heA.symm,rfl⟩
    exact hlt.not_ge (Nat.cast_le.mpr hle)

lemma Minimum.slope_le {U : System V} {Y : Submodule ℂ V} (h : Minimum U Y)
    (hp : 0 < dimC V) : slope (quotient U Y) ≤ slope U := by
  have hm := h.least ⊥ (bot_proper hp)
  rwa [quotient_slope U ⊥, weight_bot, dimC_bot, sub_zero, sub_zero] at hm

lemma dimC_quot_ker [FiniteDimensional ℂ W] (f : V →ₗ[ℂ] W) (hf : Function.Surjective f) :
    dimC (V ⧸ ker f) = dimC W := by
  have h := dimC_rank_nullity f
  rw [range_eq_top.mpr hf, dimC_top] at h
  rw [dimC_quot]
  linarith

lemma slope_quot_ker [FiniteDimensional ℂ W] (U : System V) (f : V →ₗ[ℂ] W)
    (hf : Function.Surjective f) :
    slope (quotient U (ker f)) = slope (imageSystem U f) := by
  rw [slope, slope, quotient_mass, dimC_quot_ker f hf, ← mass_image_add U f, add_sub_cancel_right]

theorem Minimum.stable {U : System V} {Y : Submodule ℂ V} (h : Minimum U Y) :
    Stable (quotient U Y) := by
  apply (stable_iff_quotient (quotient_pos h.proper)).mpr
  intro Z h₀ h₁
  let f := Z.mkQ.comp Y.mkQ
  have hf : Function.Surjective f := Z.mkQ_surjective.comp Y.mkQ_surjective
  have hr := dimC_quot_ker f hf
  have hk : ker f ≠ ⊤ := by
    intro he
    have hz := quotient_pos h₁
    rw [he, dimC_quot, dimC_top, sub_self] at hr
    exact hz.ne hr
  have hlt : dimC (V ⧸ ker f) < dimC (V ⧸ Y) := by
    rw [hr, dimC_quot]
    exact sub_lt_self _ (dimC_pos h₀)
  have he : quotient (quotient U Y) Z = imageSystem U f := by
    funext i
    exact (Submodule.map_comp Y.mkQ Z.mkQ (U i)).symm
  rw [he, ← slope_quot_ker U f hf]
  exact h.strict _ hk hlt

end SynchronousBinary.FourExact
