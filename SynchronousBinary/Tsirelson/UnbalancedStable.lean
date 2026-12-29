import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Section 3.2. Systems of four subspaces and the restriction map (3.2). -/
noncomputable section
open Module
namespace SynchronousBinary.Tsirelson
namespace FourSubspaces

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The stability inequality (3.1) with denominators cleared. -/
def Stable (X : Fin 4 → Submodule ℂ V) : Prop :=
  ∀ A : Submodule ℂ V, A ≠ ⊥ → A ≠ ⊤ →
    (∑ i, finrank ℂ (X i ⊓ A : Submodule ℂ V)) * finrank ℂ V <
      (∑ i, finrank ℂ (X i)) * finrank ℂ A

/-- The map in (3.2), with target the product of the four quotient-valued Hom spaces. -/
def restriction (X : Fin 4 → Submodule ℂ V) (Z : Fin 4 → Submodule ℂ W) :
    (V →ₗ[ℂ] W) →ₗ[ℂ] (∀ i, X i →ₗ[ℂ] (W ⧸ Z i)) where
  toFun G i := (Z i).mkQ.comp (G.comp (X i).subtype)
  map_add' G H := by ext i v; simp
  map_smul' c G := by ext i v; simp

variable {X : Fin 4 → Submodule ℂ V} {Z : Fin 4 → Submodule ℂ W}

theorem ker_restriction_iff {G : V →ₗ[ℂ] W} :
    G ∈ LinearMap.ker (restriction X Z) ↔ ∀ i, ∀ v ∈ X i, G v ∈ Z i := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h i v hv
    have h' := LinearMap.congr_fun (congrFun h i) (⟨v, hv⟩ : X i)
    exact (Submodule.Quotient.mk_eq_zero (Z i)).mp h'
  · intro h
    funext i
    ext v
    exact (Submodule.Quotient.mk_eq_zero (Z i)).mpr (h i v v.property)

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ W] in
theorem map_rank_add_intersection (G : V →ₗ[ℂ] W) (A : Submodule ℂ V) :
    finrank ℂ (A.map G) + finrank ℂ (A ⊓ LinearMap.ker G : Submodule ℂ V) = finrank ℂ A := by
  have h := (G.comp A.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
    (Submodule.equivSubtypeMap A _).finrank_eq, Submodule.map_comap_subtype] at h
  exact h

/-- The kernel and image of a proper nonzero system map would give
contradictory stability inequalities. -/
theorem bijective_of_mem_ker (hX : Stable X) (hZ : Stable Z)
    (hd : finrank ℂ V = finrank ℂ W)
    (hr : (∑ i, finrank ℂ (X i)) = ∑ i, finrank ℂ (Z i))
    {G : V →ₗ[ℂ] W} (hG : G ∈ LinearMap.ker (restriction X Z)) (hne : G ≠ 0) :
    Function.Bijective G := by
  suffices hinj : Function.Injective G from
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hinj⟩
  by_contra hnin
  have hk := hX (LinearMap.ker G) (mt LinearMap.ker_eq_bot.mp hnin)
    (mt LinearMap.ker_eq_top.mp hne)
  have hi := hZ (LinearMap.range G) (mt LinearMap.range_eq_bot.mp hne)
    (mt LinearMap.range_eq_top.mp
      (mt (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hnin))
  have hle : (∑ i, finrank ℂ ((X i).map G)) ≤
      ∑ i, finrank ℂ (Z i ⊓ LinearMap.range G : Submodule ℂ W) := by
    apply Finset.sum_le_sum
    intro i _
    apply Submodule.finrank_mono
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨ker_restriction_iff.mp hG i v hv, ⟨v, rfl⟩⟩
  have hrn := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => map_rank_add_intersection G (X i))
  rw [Finset.sum_add_distrib] at hrn
  rw [← hr, ← hd] at hi
  have hi' := lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hi
  have h := Nat.add_lt_add hk hi'
  rw [← Nat.add_mul, Nat.add_comm, hrn, ← Nat.mul_add,
    Nat.add_comm (finrank ℂ (LinearMap.ker G)), G.finrank_range_add_finrank_ker] at h
  exact lt_irrefl _ h

theorem map_eq_of_mem_ker (hX : Stable X) (hZ : Stable Z)
    (hd : finrank ℂ V = finrank ℂ W)
    (hr : (∑ i, finrank ℂ (X i)) = ∑ i, finrank ℂ (Z i))
    {G : V →ₗ[ℂ] W} (hG : G ∈ LinearMap.ker (restriction X Z)) (hne : G ≠ 0) :
    ∀ i, (X i).map G = Z i := by
  have hinj := (bijective_of_mem_ker hX hZ hd hr hG hne).1
  have hdim (i) : finrank ℂ ((X i).map G) = finrank ℂ (X i) := by
    have he := map_rank_add_intersection G (X i)
    rw [LinearMap.ker_eq_bot.mpr hinj, inf_bot_eq, finrank_bot, add_zero] at he
    exact he
  have hle (i) : (X i).map G ≤ Z i := by
    rintro _ ⟨v, hv, rfl⟩
    exact ker_restriction_iff.mp hG i v hv
  intro i
  apply Submodule.eq_of_le_of_finrank_eq (hle i)
  by_contra hne'
  have hlt := Finset.sum_lt_sum (s := Finset.univ)
    (fun i _ => Submodule.finrank_mono (hle i))
    ⟨i, Finset.mem_univ _, lt_of_le_of_ne (Submodule.finrank_mono (hle i)) hne'⟩
  simp_rw [hdim] at hlt
  exact (ne_of_lt hlt) hr


/-- Schur's lemma, also for distinct systems of equal dimension and slope. -/
theorem ker_finrank_le_one [Nontrivial V] (hX : Stable X) (hZ : Stable Z)
    (hd : finrank ℂ V = finrank ℂ W)
    (hr : (∑ i, finrank ℂ (X i)) = ∑ i, finrank ℂ (Z i)) :
    finrank ℂ (LinearMap.ker (restriction X Z)) ≤ 1 := by
  by_cases h : LinearMap.ker (restriction X Z) = ⊥
  · rw [h, finrank_bot]; exact Nat.zero_le _
  obtain ⟨G, hG, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  let e := LinearEquiv.ofBijective G (bijective_of_mem_ker hX hZ hd hr hG hne)
  have hle : LinearMap.ker (restriction X Z) ≤ Submodule.span ℂ {G} := by
    intro F hF
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (e.symm.toLinearMap.comp F)
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    have he : F v = c • G v := by
      have eq : e.symm (F v) = c • v := hv.apply_eq_smul
      change F v = c • e v
      simpa only [LinearEquiv.apply_symm_apply, map_smul] using congrArg e eq
    apply Submodule.mem_span_singleton.mpr
    refine ⟨c, Eq.symm (sub_eq_zero.mp ?_)⟩
    by_contra hn
    have hi := (bijective_of_mem_ker hX hZ hd hr
      ((LinearMap.ker (restriction X Z)).sub_mem hF
        ((LinearMap.ker (restriction X Z)).smul_mem c hG)) hn).1
    apply hv.2
    apply hi
    rw [map_zero, LinearMap.sub_apply, LinearMap.smul_apply, he, sub_self]
  exact (Submodule.finrank_mono hle).trans_eq (finrank_span_singleton hne)

/-- Target dimension of (3.2). -/
theorem restriction_target (X : Fin 4 → Submodule ℂ V) (Z : Fin 4 → Submodule ℂ W) :
    finrank ℂ (∀ i, X i →ₗ[ℂ] (W ⧸ Z i)) =
      ∑ i, finrank ℂ (X i) * (finrank ℂ W - finrank ℂ (Z i)) := by
  rw [Module.finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro i _
  rw [Module.finrank_linearMap]
  have hh := (Z i).finrank_quotient_add_finrank
  rw [← Nat.eq_sub_of_add_eq hh]

/-- The Euler bound (3.3) in an additive form. -/
theorem euler_bound (X : Fin 4 → Submodule ℂ V) (Z : Fin 4 → Submodule ℂ W) :
    finrank ℂ V * finrank ℂ W ≤
      (∑ i, finrank ℂ (X i) * (finrank ℂ W - finrank ℂ (Z i))) +
        finrank ℂ (LinearMap.ker (restriction X Z)) := by
  rw [← restriction_target, ← Module.finrank_linearMap,
    ← (restriction X Z).finrank_range_add_finrank_ker]
  exact Nat.add_le_add_right (LinearMap.range (restriction X Z)).finrank_le _

private theorem euler_pos (d : ℕ) (r : Fin 4 → ℕ)
    (hle : ∀ i, r i ≤ d) (hs : ∑ i, r i < 2 * d) :
    (∑ i, r i * (d - r i)) < d * d := by
  have hlt : ∃ i, 2 * r i < d := by
    by_contra! h
    have h' := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
    rw [← Finset.mul_sum] at h'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h'
    omega
  obtain ⟨j, hj⟩ := hlt
  have h : ∑ i, (4 : ℤ) * (r i : ℤ) * (d - r i) < ∑ _i : Fin 4, (d : ℤ) * d := by
    apply Finset.sum_lt_sum
    · intro i _
      nlinarith only [sq_nonneg ((d : ℤ) - 2 * r i)]
    · refine ⟨j, Finset.mem_univ _, ?_⟩
      have h' : (2 : ℤ) * r j < d := by exact_mod_cast hj
      nlinarith only [sq_pos_of_pos (sub_pos.mpr h')]
  have h' : 4 * (∑ i, (r i : ℤ) * (d - r i)) < 4 * ((d : ℤ) * d) := by
    rw [Finset.mul_sum]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, mul_assoc] using h
  have hh : (∑ i, ((r i * (d - r i) : ℕ) : ℤ)) < ((d * d : ℕ) : ℤ) := by
    simp only [Nat.cast_mul, Nat.cast_sub (hle _)]
    linarith only [h']
  exact_mod_cast hh

theorem euler_one (hX : Stable X)
    (hs : ∑ i, finrank ℂ (X i) < 2 * finrank ℂ V) :
    (∑ i, finrank ℂ (X i) * (finrank ℂ V - finrank ℂ (X i))) + 1 =
      finrank ℂ V * finrank ℂ V := by
  have : Nontrivial V := Module.finrank_pos_iff (R := ℂ) |>.mp (by omega)
  have he := euler_bound X X
  have hk := ker_finrank_le_one hX hX rfl rfl
  have hp := euler_pos (finrank ℂ V) (fun i => finrank ℂ (X i)) (fun i => (X i).finrank_le) hs
  omega

private theorem rank_radius_aux (d : ℕ) (r : Fin 4 → ℕ) (hle : ∀ i, r i ≤ d)
    (he : (∑ i, r i * (d - r i)) + 1 = d * d) :
    (∑ i, ((r i : ℝ) - (d : ℝ)/2)^2) = 1 := by
  have h : ((∑ i, r i * (d - r i) : ℕ) : ℝ) + 1 = (d : ℝ) * d := by exact_mod_cast he
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (hle _), Fin.sum_univ_four] at h
  rw [Fin.sum_univ_four]
  linarith only [h]

/-- Lemma 3.2, formula (3.4). -/
theorem rank_radius (hX : Stable X)
    (hs : ∑ i, finrank ℂ (X i) < 2 * finrank ℂ V) :
    (∑ i, ((finrank ℂ (X i) : ℝ) - (finrank ℂ V : ℝ)/2)^2) = 1 :=
  rank_radius_aux (finrank ℂ V) (fun i => finrank ℂ (X i)) (fun i => (X i).finrank_le)
    (euler_one hX hs)

/-- Lemma 3.2, uniqueness of the system up to linear isomorphism. -/
theorem exists_iso (hX : Stable X) (hZ : Stable Z)
    (hs : ∑ i, finrank ℂ (X i) < 2 * finrank ℂ V)
    (hd : finrank ℂ V = finrank ℂ W) (hr : ∀ i, finrank ℂ (X i) = finrank ℂ (Z i)) :
    ∃ e : V ≃ₗ[ℂ] W, ∀ i, (X i).map e.toLinearMap = Z i := by
  have hr' := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hr i)
  have hlt : finrank ℂ (∀ i, X i →ₗ[ℂ] (W ⧸ Z i)) < finrank ℂ (V →ₗ[ℂ] W) := by
    rw [restriction_target, Module.finrank_linearMap, ← hd]
    simp_rw [← hr]
    exact Nat.lt_of_succ_le (euler_one hX hs).le
  obtain ⟨G, hG, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := restriction X Z) hlt)
  exact ⟨LinearEquiv.ofBijective G (bijective_of_mem_ker hX hZ hd hr' hG hn),
    map_eq_of_mem_ker hX hZ hd hr' hG hn⟩

private theorem int_square (z : ℤ) : -z ≤ z^2 := by
  by_cases h : 0 ≤ z
  · exact le_trans (by omega : -z ≤ 0) (sq_nonneg _)
  · nlinarith only [mul_nonneg_of_nonpos_of_nonpos (by omega : z ≤ 0) (by omega : z + 1 ≤ 0)]

/-- A short way of checking the mixed Euler bound, without having to enumerate
the odd and even patterns separately. -/
private theorem mixed_euler_nonneg (d : ℕ) (r z : Fin 4 → ℕ)
    (hr : ∀ i, r i ≤ d) (hz : ∀ i, z i ≤ d) (hs : ∑ i, r i < 2 * d)
    (he : (∑ i, r i * (d - r i)) + 1 = d * d)
    (hf : (∑ i, z i * (d - z i)) + 1 = d * d)
    (hg : (∑ i, r i) = ∑ i, z i) :
    (∑ i, r i * (d - z i)) ≤ d * d := by
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => int_square ((r i : ℤ) + z i - d))
  have h1 : ((∑ i, r i * (d - r i) : ℕ) : ℤ) + 1 = (d : ℤ) * d := by exact_mod_cast he
  have h2 : ((∑ i, z i * (d - z i) : ℕ) : ℤ) + 1 = (d : ℤ) * d := by exact_mod_cast hf
  have h3 : (∑ i, (r i : ℤ)) = ∑ i, (z i : ℤ) := by exact_mod_cast hg
  have h4 : (∑ i, (r i : ℤ)) + 1 ≤ 2 * d := by exact_mod_cast (Nat.succ_le_of_lt hs)
  have h5 := congrArg (fun a : ℤ => a * d) h3
  have h6 : ((∑ i, r i * (d - z i) : ℕ) : ℤ) ≤ (d : ℤ) * d := by
    simp only [Fin.sum_univ_four, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (hr _),
      Nat.cast_sub (hz _)] at h1 h2 h5 hsum h4 h3 ⊢
    linarith only [h1, h2, h3, h4, h5, hsum]
  exact_mod_cast h6

/-- Surjectivity also holds between any stable systems of the same dimension
and slope strictly below two, including all four cyclic shifts. -/
theorem restriction_surjective (hX : Stable X) (hZ : Stable Z)
    (hs : ∑ i, finrank ℂ (X i) < 2 * finrank ℂ V) (hd : finrank ℂ V = finrank ℂ W)
    (hr : (∑ i, finrank ℂ (X i)) = ∑ i, finrank ℂ (Z i)) :
    Function.Surjective (restriction X Z) := by
  have h := (restriction X Z).finrank_range_add_finrank_ker
  rw [Module.finrank_linearMap, ← hd] at h
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (LinearMap.range _).finrank_le
  rw [restriction_target, ← hd]
  by_cases hk : LinearMap.ker (restriction X Z) = ⊥
  · rw [hk, finrank_bot, add_zero] at h
    rw [h]
    have hz := euler_one hZ (by rw [← hr, ← hd]; exact hs)
    rw [← hd] at hz
    exact mixed_euler_nonneg (finrank ℂ V) (fun i => finrank ℂ (X i))
      (fun i => finrank ℂ (Z i)) (fun i => (X i).finrank_le)
      (fun i => hd.symm ▸ (Z i).finrank_le) hs (euler_one hX hs) hz hr
  · have : Nontrivial V := Module.finrank_pos_iff (R := ℂ) |>.mp (by omega)
    obtain ⟨G, hG, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
    have hu := ker_finrank_le_one hX hZ hd hr
    have heq (i) : finrank ℂ (Z i) = finrank ℂ (X i) := by
      have he := map_rank_add_intersection G (X i)
      rw [map_eq_of_mem_ker hX hZ hd hr hG hn,
        LinearMap.ker_eq_bot.mpr (bijective_of_mem_ker hX hZ hd hr hG hn).1,
        inf_bot_eq, finrank_bot, add_zero] at he
      exact he
    simp_rw [heq]
    have he := euler_one hX hs
    omega

/-- Lemma 3.2, final assertion, for every permutation of the four labels. -/
theorem restriction_permutation (hX : Stable X)
    (hs : ∑ i, finrank ℂ (X i) < 2 * finrank ℂ V) (σ : Equiv.Perm (Fin 4)) :
    Function.Surjective (restriction X (X ∘ σ)) := by
  have hZ : Stable (X ∘ σ) := by
    intro A h0 h1
    have h := hX A h0 h1
    simpa only [Function.comp_apply,
      Equiv.sum_comp σ (fun i => finrank ℂ (X i ⊓ A : Submodule ℂ V)),
      Equiv.sum_comp σ (fun i => finrank ℂ (X i))] using h
  apply restriction_surjective hX hZ hs rfl
  exact (Equiv.sum_comp σ (fun i => finrank ℂ (X i))).symm

end FourSubspaces
end SynchronousBinary.Tsirelson
