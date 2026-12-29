import SynchronousBinary.Tsirelson.UnbalancedStable
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! Proposition 3.3. First minimize the slope and then the quotient dimension.
The comparison includes linear maps with arbitrary finite dimensional target.
All final inequalities use natural numbers and have denominators cleared. -/
noncomputable section
open Module
namespace SynchronousBinary.Tsirelson.FourSubspaces

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private theorem choose_slope {S : Set (ℕ × ℕ)} (hf : S.Finite) (hn : S.Nonempty)
    (hp : ∀ p ∈ S, 0 < p.2) :
    ∃ p ∈ S, ∀ q ∈ S, p.1 * q.2 ≤ q.1 * p.2 ∧
      (q.2 < p.2 → p.1 * q.2 < q.1 * p.2) := by
  let f (p : ℕ × ℕ) := toLex ((p.1 : ℚ) / p.2, p.2)
  obtain ⟨p, h, hmin⟩ := Set.exists_min_image S f hf hn
  refine ⟨p, h, fun q hq => ?_⟩
  have hp₀ : 0 < (p.2 : ℚ) := by exact_mod_cast hp p h
  have hq₀ : 0 < (q.2 : ℚ) := by exact_mod_cast hp q hq
  have hh : (p.1 : ℚ) / p.2 < (q.1 : ℚ) / q.2 ∨
      (p.1 : ℚ) / p.2 = (q.1 : ℚ) / q.2 ∧ p.2 ≤ q.2 :=
    Prod.Lex.toLex_le_toLex.mp (hmin q hq)
  rcases hh with hh | ⟨hh, hdim⟩
  · have hl : p.1 * q.2 < q.1 * p.2 := by exact_mod_cast (div_lt_div_iff₀ hp₀ hq₀).mp hh
    exact ⟨hl.le, fun _ => hl⟩
  · have he : p.1 * q.2 = q.1 * p.2 := by
      exact_mod_cast (div_eq_div_iff hp₀.ne' hq₀.ne').mp hh
    exact ⟨he.le, fun hlt => (hdim.not_gt hlt).elim⟩

private theorem min_quotient (U : Fin 4 → Submodule ℂ V)
    (hv : 0 < finrank ℂ V) :
    ∃ K : Submodule ℂ V, 0 < finrank ℂ (V ⧸ K) ∧
    ∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (G : V →ₗ[ℂ] W),
      0 < finrank ℂ (LinearMap.range G) →
      let x := ∑ i, finrank ℂ ((U i).map K.mkQ)
      let y := ∑ i, finrank ℂ ((U i).map G)
      x * finrank ℂ (LinearMap.range G) ≤ y * finrank ℂ (V ⧸ K) ∧
        (finrank ℂ (LinearMap.range G) < finrank ℂ (V ⧸ K) →
          x * finrank ℂ (LinearMap.range G) < y * finrank ℂ (V ⧸ K)) := by
  let S : Set (ℕ × ℕ) := {p | 0 < p.2 ∧ ∃ L : Submodule ℂ V,
    p = (∑ i, finrank ℂ ((U i).map L.mkQ), finrank ℂ (V ⧸ L))}
  have hf : S.Finite := by
    apply (Set.finite_Iic ((∑ i, finrank ℂ (U i)), finrank ℂ V)).subset
    rintro _ ⟨_, L, rfl⟩
    constructor
    · change (∑ i, finrank ℂ ((U i).map L.mkQ)) ≤ ∑ i, finrank ℂ (U i)
      apply Finset.sum_le_sum
      intro i _
      exact Nat.le.intro (map_rank_add_intersection L.mkQ (U i))
    · exact Nat.le.intro L.finrank_quotient_add_finrank
  have hn : S.Nonempty := by
    have hb := (⊥ : Submodule ℂ V).finrank_quotient_add_finrank
    rw [finrank_bot, add_zero] at hb
    exact ⟨(_, _), hb.symm ▸ hv, ⊥, rfl⟩
  obtain ⟨_, ⟨hk, K, rfl⟩, hmin⟩ := choose_slope hf hn (fun _ h => h.1)
  refine ⟨K, hk, ?_⟩
  intro W _ _ _ G hg
  apply hmin ((∑ i, finrank ℂ ((U i).map G)), finrank ℂ (LinearMap.range G))
  refine ⟨hg, LinearMap.ker G, Prod.ext ?_ ?_⟩
  · dsimp only
    apply Finset.sum_congr rfl
    intro i _
    have h := map_rank_add_intersection (LinearMap.ker G).mkQ (U i)
    rw [Submodule.ker_mkQ] at h
    exact Nat.add_right_cancel ((map_rank_add_intersection G (U i)).trans h.symm)
  · exact Nat.add_right_cancel (G.finrank_range_add_finrank_ker.trans
      (LinearMap.ker G).finrank_quotient_add_finrank.symm)

/-- A nonzero quotient of minimal slope and then minimal dimension is stable.
Every map, including a map into a larger ambient vector space, has image slope
at least that of the chosen quotient. -/
theorem minimal_stable_quotient (U : Fin 4 → Submodule ℂ V)
    (hs : ∑ i, finrank ℂ (U i) < 2 * finrank ℂ V) :
    ∃ K : Submodule ℂ V, let π := K.mkQ
      let X := fun i => (U i).map π
      Stable X ∧ (∑ i, finrank ℂ (X i)) < 2 * finrank ℂ (V ⧸ K) ∧
      ∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (G : V →ₗ[ℂ] W),
      (∑ i, finrank ℂ (X i)) * finrank ℂ (LinearMap.range G) ≤
      (∑ i, finrank ℂ ((U i).map G)) * finrank ℂ (V ⧸ K) := by
  have hv : 0 < finrank ℂ V := by omega
  obtain ⟨K, hk, hmin⟩ := min_quotient U hv
  let X := fun i => (U i).map K.mkQ
  refine ⟨K, ?_, ?_, ?_⟩
  · intro A hA hA'
    let G := A.mkQ.comp K.mkQ
    have hg : finrank ℂ (LinearMap.range G) = finrank ℂ ((V ⧸ K) ⧸ A) := by
      have hsurj : Function.Surjective G := by
        intro x
        obtain ⟨y,rfl⟩ := A.mkQ_surjective x
        obtain ⟨z,rfl⟩ := K.mkQ_surjective y
        exact ⟨z,rfl⟩
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
    have hdim := A.finrank_quotient_add_finrank
    have hsmall := Submodule.finrank_lt hA'
    have hpos : 0 < finrank ℂ A := by
      obtain ⟨a, ha, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA
      exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨a,ha⟩, fun h => hne (congrArg Subtype.val h)⟩
    have h := (hmin G (by omega)).2 (by omega)
    have hr (i : Fin 4) : finrank ℂ ((U i).map G) +
        finrank ℂ ((X i ⊓ A : Submodule ℂ (V ⧸ K))) = finrank ℂ (X i) := by
      have ha := map_rank_add_intersection A.mkQ (X i)
      rw [Submodule.ker_mkQ] at ha
      unfold G
      rw [Submodule.map_comp]
      exact ha
    have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hr i)
    rw [Finset.sum_add_distrib] at hh
    rw [hg] at h
    nlinarith only [h, congrArg (fun z : ℕ => z * finrank ℂ (V ⧸ K)) hh,
      congrArg (fun z : ℕ => (∑ i, finrank ℂ (X i)) * z) hdim]
  · have hg : 0 < finrank ℂ (LinearMap.range (LinearMap.id : V →ₗ[ℂ] V)) := by
      rw [LinearMap.range_id, finrank_top]; exact hv
    have h := (hmin (LinearMap.id : V →ₗ[ℂ] V) hg).1
    rw [LinearMap.range_id, finrank_top] at h
    have he (i : Fin 4) : (U i).map (LinearMap.id : V →ₗ[ℂ] V) = U i := Submodule.map_id _
    have he' : (∑ i, finrank ℂ ((U i).map (LinearMap.id : V →ₗ[ℂ] V))) =
        ∑ i, finrank ℂ (U i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [he]
    rw [he'] at h
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (finrank ℂ V))
    exact h.trans_lt (by nlinarith only [Nat.mul_lt_mul_of_pos_right hs hk])
  · intro W _ _ _ G
    by_cases h : 0 < finrank ℂ (LinearMap.range G)
    · exact (hmin G h).1
    rw [Nat.eq_zero_of_not_pos h, mul_zero]
    exact Nat.zero_le _

end SynchronousBinary.Tsirelson.FourSubspaces
