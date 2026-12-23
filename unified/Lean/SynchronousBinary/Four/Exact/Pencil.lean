import SynchronousBinary.Four.Exact.Pairing
import SynchronousBinary.Four.Approximation.FourWeightDefinitions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Tactic.FinCases

/-!
# The coefficient pencil (4.8)

The all-ones specialization is injective. After composing with a left
inverse, any exceptional parameter on a parallel line must be a negative
eigenvalue. We work over ℂ and subsequently restrict coefficients to ℝ.
-/
noncomputable section
namespace SynchronousBinary.FourExact
open Module LinearMap FourGraded

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

lemma weights_add (a b : Fin 6 → ℂ) (i j : Fin 4) :
    sixWeights (a + b) i j = sixWeights a i j + sixWeights b i j := by
  fin_cases i <;> fin_cases j <;> simp [sixWeights]

lemma weights_smul (r : ℂ) (a : Fin 6 → ℂ) (i j : Fin 4) :
    sixWeights (r • a) i j = r * sixWeights a i j := by
  fin_cases i <;> fin_cases j <;> simp [sixWeights]

lemma weights_one (i j : Fin 4) :
    sixWeights (1 : Fin 6 → ℂ) i j = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> simp [sixWeights]

def weighted (c : Fin 6 → ℂ) (F : Fin 4 → End ℂ V) (i : Fin 4) : End ℂ V :=
  ∑ j, sixWeights c i j • F j

lemma weighted_apply (c : Fin 6 → ℂ) (F : Fin 4 → End ℂ V) (i : Fin 4) (x : V) :
    weighted c F i x = ∑ j, sixWeights c i j • F j x := by
  simp [weighted, LinearMap.sum_apply]

/-- The two spaces of (4.8) are realized by a submodule and a dependent product. -/
def pencil (U Z : System V) : (Fin 6 → ℂ) →ₗ[ℂ] arrows U Z →ₗ[ℂ] Obstructions Z U where
  toFun c :=
    { toFun := fun F i => boundary Z U (weighted c F.val i) i
      map_add' := by
        intro F G
        ext i x
        simp [boundary_apply, weighted_apply, smul_add, Finset.sum_add_distrib, -Submodule.mkQ_apply]
      map_smul' := by
        intro r F
        ext i x
        simp [boundary_apply, weighted_apply, smul_comm _ r, ← Finset.smul_sum] }
  map_add' := by
    intro a b
    ext F i x
    simp [boundary_apply, weighted_apply, weights_add, add_smul, Finset.sum_add_distrib, -Submodule.mkQ_apply]
  map_smul' := by
    intro r a
    ext F i x
    simp [boundary_apply, weighted_apply, weights_smul, mul_smul, ← Finset.smul_sum]

def Good (c : Fin 6 → ℂ) (U Z : System V) : Prop := Function.Injective (pencil U Z c)

lemma pencil_eq_zero {c : Fin 6 → ℂ} {U Z : System V} {F : arrows U Z} :
    pencil U Z c F = 0 ↔ ∀ i x, x ∈ Z i → (∑ j, sixWeights c i j • F.val j x) ∈ U i := by
  constructor
  · intro h i x hx
    have he : (U i).mkQ (weighted c F.val i x) = 0 :=
      LinearMap.congr_fun (congrFun h i) ⟨x,hx⟩
    rw [weighted_apply] at he
    exact (Submodule.Quotient.mk_eq_zero _).mp he
  · intro h
    ext i x
    change (U i).mkQ (weighted c F.val i x) = 0
    rw [weighted_apply]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (h _ _ x.property)

lemma Good.vanish {c : Fin 6 → ℂ} {U Z : System V} (h : Good c U Z)
    (F : Fin 4 → End ℂ V) (hi : ∀ j x, F j x ∈ U j)
    (hk : ∀ j x, x ∈ Z j → F j x = 0)
    (hw : ∀ i x, x ∈ Z i → (∑ j, sixWeights c i j • F j x) ∈ U i) : F = 0 := by
  let G : arrows U Z := ⟨F,hi,hk⟩
  have he : G = 0 := h ((pencil_eq_zero.mpr hw).trans (map_zero _).symm)
  exact congrArg Subtype.val he

variable [FiniteDimensional ℂ V]

theorem Stable.good_one {U : System V} (hu : Stable U) (hs : slope U < 2)
    (σ : Equiv.Perm (Fin 4)) : Good 1 U (U ∘ σ) := by
  rw [Good, ← ker_eq_bot, ker_eq_bot']
  intro F hF
  apply hu.arrows_vanish hs σ F
  rw [preserves_iff]
  intro i x hx
  rw [LinearMap.sum_apply]
  have he := pencil_eq_zero.mp hF i x hx
  convert he using 1
  apply Finset.sum_congr rfl
  intro j _
  rw [weights_one]
  split
  · subst j; simp [F.property.2 i x hx]
  · rw [one_smul]

/-- Along the direction of any injective member of a pencil, at most
finitely many translates can fail injectivity. -/
lemma pencil_injective_translate {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ X]
    (A B : X →ₗ[ℂ] Y) (hb : Function.Injective B) :
    ∃ n : ℕ, Function.Injective (A + (n : ℂ) • B) := by
  obtain ⟨L,hL⟩ := B.exists_leftInverse_of_injective (ker_eq_bot.mpr hb)
  let T : End ℂ X := L.comp A
  have hi : Function.Injective (fun n : ℕ => -(n : ℂ)) := by
    intro n m he
    exact_mod_cast neg_injective he
  have hex : ∃ k : ℕ, -(k : ℂ) ∉ spectrum ℂ T := by
    by_contra! h
    apply Set.infinite_range_of_injective hi
    exact T.finite_spectrum.subset (Set.range_subset_iff.mpr h)
  obtain ⟨k,hk⟩ := hex
  refine ⟨k, ker_eq_bot.mp (ker_eq_bot'.mpr fun x hx => ?_)⟩
  by_contra hne
  apply hk
  apply Module.End.hasEigenvalue_iff_mem_spectrum.mp
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := x)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hne⟩
  have h := congrArg L hx
  have he : L (B x) = x := LinearMap.congr_fun hL x
  rw [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, he, map_zero] at h
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left h

/-- Openness needs no topology on the abstract vector spaces: choose
coordinates first, and use the norm topology there. -/
lemma isOpen_injective_pencil {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]
    (D : (Fin 6 → ℂ) →ₗ[ℂ] X →ₗ[ℂ] Y) :
    IsOpen {c | Function.Injective (D c)} := by
  let e := (Module.finBasis ℂ X).equivFun
  let f := (Module.finBasis ℂ Y).equivFun
  let L : (X →ₗ[ℂ] Y) ≃ₗ[ℂ]
      ((Fin (finrank ℂ X) → ℂ) →ₗ[ℂ] (Fin (finrank ℂ Y) → ℂ)) := e.arrowCongr f
  let T := LinearMap.toContinuousLinearMap.toLinearMap.comp (L.toLinearMap.comp D)
  have he : {c | Function.Injective (D c)} = T ⁻¹' {A | Function.Injective ⇑A} := by
    ext c
    change Function.Injective (D c) ↔ Function.Injective (f ∘ D c ∘ e.symm)
    exact ⟨fun h => f.injective.comp (h.comp e.symm.injective),
      fun h => h.of_comp.of_comp_right e.symm.surjective⟩
  rw [he]
  exact ContinuousLinearMap.isOpen_injective.preimage T.continuous_of_finiteDimensional

def complexWeights (a : Fin 6 → ℝ) : Fin 6 → ℂ := fun i => a i

lemma complexWeights_apply (a : Fin 6 → ℝ) (i j : Fin 4) :
    sixWeights (complexWeights a) i j = ((sixWeights a i j : ℝ) : ℂ) := by
  fin_cases i <;> fin_cases j <;> simp [complexWeights, sixWeights]

lemma isOpen_good (U Z : System V) : IsOpen {a | Good (complexWeights a) U Z} := by
  have hc : Continuous complexWeights := continuous_pi fun i => Complex.continuous_ofReal.comp
    (continuous_apply i)
  exact (isOpen_injective_pencil (pencil U Z)).preimage hc

/-- The quotient-map coordinates on the source of (4.8). -/
def arrowsEquiv (U Z : System V) :
    arrows U Z ≃ₗ[ℂ] ((i : Fin 4) → V ⧸ Z i →ₗ[ℂ] U i) where
  toFun F i := (Z i).liftQ ((F.val i).codRestrict _ (F.property.1 i))
    (fun x hx => LinearMap.mem_ker.mpr (Subtype.ext (F.property.2 i x hx)))
  invFun G := ⟨fun i => (U i).subtype.comp ((G i).comp (Z i).mkQ),
    fun i x => (G i ((Z i).mkQ x)).property, fun i x hx => by
      have hz : (Z i).mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
      simp only [LinearMap.comp_apply, hz, map_zero]⟩
  left_inv F := by
    apply Subtype.ext
    funext i
    exact LinearMap.ext fun _ => rfl
  right_inv G := by
    ext i x
    rfl
  map_add' F G := by
    ext i x
    rfl
  map_smul' a F := by
    ext i x
    rfl

lemma dimC_arrows (U Z : System V) :
    dimC (arrows U Z) = ∑ i, (dimC V - dimC (Z i)) * dimC (U i) := by
  calc
    _ = ∑ i, dimC (V ⧸ Z i →ₗ[ℂ] U i) := by
      unfold dimC
      rw [(arrowsEquiv U Z).finrank_eq, finrank_pi_fintype, Nat.cast_sum]
    _ = _ := by simp_rw [dimC_hom, dimC_quot]

lemma pencil_square (U : System V) (σ : Equiv.Perm (Fin 4)) :
    dimC (arrows U (U ∘ σ)) = dimC (Obstructions (U ∘ σ) U) := by
  have he : (∑ i, dimC ((U ∘ σ) i)) = ∑ i, dimC (U i) := mass_perm U σ
  rw [dimC_arrows, dimC_obstructions]
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, he]
  ring

theorem pencil_bijective {U : System V} {σ : Equiv.Perm (Fin 4)} {c : Fin 6 → ℂ}
    (hg : Good c U (U ∘ σ)) : Function.Bijective (pencil U (U ∘ σ) c) :=
  ⟨hg, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Nat.cast_injective (R := ℝ) (pencil_square U σ))).mp hg⟩

end SynchronousBinary.FourExact
