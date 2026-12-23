import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Four subspaces (Section 4.1)

Dimensions are cast to the reals for the slope calculations. The integral
Euler form is recovered from rank-nullity in `Euler.lean`.
-/
noncomputable section
namespace SynchronousBinary.FourExact
open Module LinearMap

abbrev System (V : Type*) [AddCommGroup V] [Module ℂ V] := Fin 4 → Submodule ℂ V

def dimC (V : Type*) [AddCommGroup V] [Module ℂ V] : ℝ := finrank ℂ V

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def mass (U : System V) : ℝ := ∑ i, dimC (U i)

def slope (U : System V) : ℝ := mass U / dimC V

def weight (U : System V) (Y : Submodule ℂ V) : ℝ :=
  ∑ i, dimC (U i ⊓ Y : Submodule ℂ V)

/-- Strict stability, (4.1), including the nonzero ambient space convention. -/
structure Stable (U : System V) : Prop where
  pos : 0 < dimC V
  lt : ∀ Y : Submodule ℂ V, Y ≠ ⊥ → Y ≠ ⊤ → weight U Y < slope U * dimC Y

def imageSystem (U : System V) (f : V →ₗ[ℂ] W) : System W := fun i => (U i).map f

def Preserves (U : System V) (Z : System W) (f : V →ₗ[ℂ] W) : Prop :=
  ∀ i, (U i).map f ≤ Z i

lemma dimC_nonneg (V : Type*) [AddCommGroup V] [Module ℂ V] : 0 ≤ dimC V :=
  Nat.cast_nonneg _

variable [FiniteDimensional ℂ V]

lemma dimC_pos {Y : Submodule ℂ V} (h : Y ≠ ⊥) : 0 < dimC Y := by
  unfold dimC
  exact_mod_cast Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp h)

lemma dimC_mono {U Z : Submodule ℂ V} (h : U ≤ Z) : dimC U ≤ dimC Z :=
  Nat.cast_le.mpr (Submodule.finrank_mono h)

lemma eq_of_dimC {U Z : Submodule ℂ V} (h : U ≤ Z) (he : dimC U = dimC Z) : U = Z :=
  Submodule.eq_of_le_of_finrank_le h (le_of_eq (Nat.cast_injective (R := ℝ) he.symm))

omit [FiniteDimensional ℂ V] in
lemma dimC_top : dimC (⊤ : Submodule ℂ V) = dimC V := by simp [dimC]

omit [FiniteDimensional ℂ V] in
lemma dimC_bot : dimC (⊥ : Submodule ℂ V) = 0 := by simp [dimC]

lemma dimC_le (Y : Submodule ℂ V) : dimC Y ≤ dimC V :=
  Nat.cast_le.mpr Y.finrank_le

lemma dimC_lt {Y : Submodule ℂ V} (h : Y ≠ ⊤) : dimC Y < dimC V :=
  lt_of_le_of_ne (dimC_le Y) (fun he => h (eq_of_dimC le_top (he.trans dimC_top.symm)))

omit [FiniteDimensional ℂ V] in
lemma dimC_map_inj {f : V →ₗ[ℂ] W} (hf : Function.Injective f) (Y : Submodule ℂ V) :
    dimC (Y.map f) = dimC Y := by
  unfold dimC
  rw [(Y.equivMapOfInjective f hf).finrank_eq]

lemma dimC_rank_nullity (f : V →ₗ[ℂ] W) :
    dimC (range f) + dimC (ker f) = dimC V := by
  unfold dimC
  exact_mod_cast f.finrank_range_add_finrank_ker

lemma dimC_map_add_inf (Y : Submodule ℂ V) (f : V →ₗ[ℂ] W) :
    dimC (Y.map f) + dimC (Y ⊓ ker f : Submodule ℂ V) = dimC Y := by
  have h := dimC_rank_nullity (f.domRestrict Y)
  rw [range_domRestrict, ker_domRestrict,
    ← dimC_map_inj Y.subtype_injective (Submodule.comap Y.subtype (ker f)),
    Submodule.map_comap_subtype] at h
  exact h

lemma mass_image_add (U : System V) (f : V →ₗ[ℂ] W) :
    mass (imageSystem U f) + weight U (ker f) = mass U := by
  unfold mass weight imageSystem
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => dimC_map_add_inf (U i) f

omit [FiniteDimensional ℂ V] in
lemma weight_bot (U : System V) : weight U ⊥ = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [inf_bot_eq]
  exact dimC_bot

omit [FiniteDimensional ℂ V] in
lemma slope_mul (U : System V) (h : 0 < dimC V) : slope U * dimC V = mass U :=
  div_mul_cancel₀ _ h.ne'

omit [FiniteDimensional ℂ V] in
lemma mass_nonneg (U : System V) : 0 ≤ mass U :=
  Finset.sum_nonneg fun _ _ => dimC_nonneg _

omit [FiniteDimensional ℂ V] in
lemma Preserves.apply {U : System V} {Z : System W} {f : V →ₗ[ℂ] W}
    (h : Preserves U Z f) (i : Fin 4) {x : V} (hx : x ∈ U i) : f x ∈ Z i :=
  h i (Submodule.mem_map_of_mem hx)

omit [FiniteDimensional ℂ V] in
lemma preserves_iff {U : System V} {Z : System W} {f : V →ₗ[ℂ] W} :
    Preserves U Z f ↔ ∀ i x, x ∈ U i → f x ∈ Z i := by
  refine ⟨fun h i _ hx => h.apply i hx, ?_⟩
  rintro h i _ ⟨x,hx,rfl⟩
  exact h i x hx

variable [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ V] in
lemma Preserves.mass_le {U : System V} {Z : System W} {f : V →ₗ[ℂ] W}
    (h : Preserves U Z f) : mass (imageSystem U f) ≤ weight Z (range f) :=
  Finset.sum_le_sum fun i _ => dimC_mono (le_inf (h i)
    (by rw [← Submodule.map_top]; exact Submodule.map_mono le_top))

omit [FiniteDimensional ℂ W] in
/-- A nonzero proper quotient of a stable system has larger slope. -/
lemma Stable.quotient_lt {U : System V} (h : Stable U) (f : V →ₗ[ℂ] W)
    (hf : f ≠ 0) (hk : ker f ≠ ⊥) :
    slope U * dimC (range f) < mass (imageSystem U f) := by
  have hlt := h.lt _ hk (mt ker_eq_top.mp hf)
  have he := slope_mul U h.pos
  rw [← dimC_rank_nullity f, mul_add] at he
  linarith [mass_image_add U f]

/-- The Schur property for systems with the same slope and dimension. -/
theorem Stable.iso_of_nonzero {U : System V} {Z : System W}
    (hU : Stable U) (hZ : Stable Z) (hd : dimC V = dimC W) (hs : slope U = slope Z)
    {f : V →ₗ[ℂ] W} (hf : Preserves U Z f) (hne : f ≠ 0) :
    Function.Bijective f ∧ ∀ i, (U i).map f = Z i := by
  have hinj : Function.Injective f := by
    rw [← ker_eq_bot]
    by_contra hk
    have hr : range f ≠ ⊤ := by
      intro he
      have hrk := dimC_rank_nullity f
      rw [he, dimC_top, hd] at hrk
      linarith [dimC_pos hk]
    have hlt := hU.quotient_lt f hne hk
    rw [hs] at hlt
    exact (not_lt_of_ge hf.mass_le) ((hZ.lt _ (mt range_eq_bot.mp hne) hr).trans hlt)
  have hb : Function.Bijective f :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Nat.cast_injective (R := ℝ) hd)).mp hinj⟩
  have he : mass (imageSystem U f) = mass Z := by
    rw [← slope_mul Z hZ.pos, ← hs, ← hd, slope_mul U hU.pos]
    exact Finset.sum_congr rfl fun i _ => dimC_map_inj hinj (U i)
  have hall := (Finset.sum_eq_sum_iff_of_le
    (s := Finset.univ) (fun i _ => dimC_mono (hf i))).mp he
  exact ⟨hb, fun i => eq_of_dimC (hf i) (hall i (Finset.mem_univ i))⟩

lemma Stable.scalar {U : System V} (hU : Stable U)
    {f : Module.End ℂ V} (hf : Preserves U U f) :
    ∃ c : ℂ, f = c • LinearMap.id := by
  have : Nontrivial V := finrank_pos_iff (R := ℂ) |>.mp (by
    have h := hU.pos
    unfold dimC at h
    exact_mod_cast h)
  obtain ⟨c,hc⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ f
  have hev := Module.End.hasEigenvalue_iff_mem_spectrum.mpr hc
  obtain ⟨x,hx,hne⟩ := hev.exists_hasEigenvector
  refine ⟨c, sub_eq_zero.mp ?_⟩
  by_contra hn
  have hp : Preserves U U (f - c • LinearMap.id) :=
    preserves_iff.mpr fun i y hy => (U i).sub_mem (hf.apply i hy) ((U i).smul_mem c hy)
  have hinj := (hU.iso_of_nonzero hU rfl rfl hp hn).1.1
  apply hne
  apply hinj
  rw [map_zero, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
  exact sub_eq_zero.mpr (Module.End.mem_eigenspace_iff.mp hx)

end SynchronousBinary.FourExact
