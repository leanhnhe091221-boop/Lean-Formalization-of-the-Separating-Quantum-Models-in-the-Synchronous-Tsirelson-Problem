import SynchronousBinary.Tsirelson.SmallStationary
import SynchronousBinary.Tsirelson.UnbalancedShift
import SynchronousBinary.Tsirelson.UnbalancedLimitEuler
import SynchronousBinary.Tsirelson.SmallQuotient

/-! Section 3.3. The minimal quotient is an isomorphism when the
coefficient tests are injective and the tuple is irreducible. -/
noncomputable section
open Module
namespace SynchronousBinary.Tsirelson.FourSubspaces

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ W] in
theorem stable_pullback (π : V →ₗ[ℂ] W) (hp : Function.Bijective π)
    (U : Fin 4 → Submodule ℂ V) (hX : Stable (fun i => (U i).map π)) :
    Stable U := by
  have hr : finrank ℂ V = finrank ℂ W := (LinearEquiv.ofBijective π hp).finrank_eq
  have he (A : Submodule ℂ V) : finrank ℂ (A.map π) = finrank ℂ A := by
    have h := map_rank_add_intersection π A
    rw [LinearMap.ker_eq_bot.mpr hp.1, inf_bot_eq, finrank_bot, add_zero] at h
    exact h
  intro A ha hb
  have ha' : A.map π ≠ ⊥ := by
    intro hz
    apply ha
    apply Submodule.finrank_eq_zero.mp
    rw [← he A, hz, finrank_bot]
  have hb' : A.map π ≠ ⊤ := by
    intro hz
    apply hb
    apply Submodule.eq_top_of_finrank_eq
    rw [← he A, hz, finrank_top, hr]
  have h := hX (A.map π) ha' hb'
  simp only [← hr, he] at h
  apply lt_of_le_of_lt _ h
  apply Nat.mul_le_mul_right
  apply Finset.sum_le_sum
  intro i _
  rw [← he (U i ⊓ A)]
  exact Submodule.finrank_mono (le_inf (Submodule.map_mono inf_le_left)
    (Submodule.map_mono inf_le_right))

theorem stable_of_kernelCondition {a : Fin 6 → ℝ} {D : ℕ}
    (hk : kernelCondition a D) (hd : finrank ℂ V ≤ D)
    (P : Fin 4 → V →ₗ[ℂ] V) (U : Fin 4 → Submodule ℂ V)
    (hU : ∀ i v, P i v ∈ U i)
    (hP : ∀ i, ∀ v ∈ U i, P i v = v)
    (hcomm : ∀ i, ∀ v ∈ U i, (∑ j, ((FourGraded.sixWeights a i j : ℝ) : ℂ) • P j v) ∈ U i)
    (hir : ∀ A : Submodule ℂ V, (∀ i, ∀ v ∈ A, P i v ∈ A) → A = ⊥ ∨ A = ⊤)
    (hs : ∑ i, finrank ℂ (U i) < 2 * finrank ℂ V) : Stable U := by
  obtain ⟨K, hK⟩ := minimal_stable_quotient U hs
  let π := K.mkQ
  let N := testMap π P
  obtain ⟨hX, hlt, hmin⟩ := hK
  have hr := K.finrank_quotient_add_finrank
  have hD : finrank ℂ (V ⧸ K) ≤ D := by omega
  have hT : (LinearMap.ker π).map N = ⊥ := by
    by_contra hn
    have ht : 0 < finrank ℂ ((LinearMap.ker π).map N) :=
      Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hn)
    have hm := refined_slope π N K.mkQ_surjective U (hmin (π.prod N))
    obtain ⟨σ, G, hne, hG⟩ := shift_hom (fun i => (U i).map π)
      (fun i => gainSubspace π N (U i)) ht hlt hm
    exact hne (testMap_no_hom hk hD π P U hU hP hcomm hX hlt σ G hG)
  have hinv : ∀ i, ∀ v ∈ LinearMap.ker π, P i v ∈ LinearMap.ker π := by
    intro i v hv
    have hn : N v ∈ (LinearMap.ker π).map N := ⟨v, hv, rfl⟩
    rw [hT, Submodule.mem_bot] at hn
    exact congrFun hn i
  rcases hir _ hinv with hbot | htop
  · exact stable_pullback π ⟨LinearMap.ker_eq_bot.mp hbot, K.mkQ_surjective⟩ U hX
  · unfold π at htop
    rw [Submodule.ker_mkQ] at htop
    have he : finrank ℂ K = finrank ℂ V := by rw [htop, finrank_top]
    omega

open MatrixAnalysis

/-- The pointwise implication of the coefficient test (3.8) in Proposition 3.3. -/
theorem stationary_stable_of_kernelCondition {a : Fin 6 → ℝ} {D d : ℕ}
    (hk : kernelCondition a D) (hd : d ≤ D)
    (P : Fin 4 → CMatrix d) (hp : ∀ i, IsMatrixProjection (P i))
    (hir : IrreducibleFour P) (hst : StationaryFour a P)
    (hs : (∑ i, (P i).rank) < 2 * d) :
    Stable (fun i => LinearMap.range (P i).mulVecLin) ∧
      ∑ i, (((P i).rank : ℝ) - (d : ℝ)/2)^2 = 1 := by
  have he : finrank ℂ (Fin d → ℂ) = d := by simp
  have hs' : (∑ i, finrank ℂ (LinearMap.range (P i).mulVecLin)) <
      2 * finrank ℂ (Fin d → ℂ) := by rw [he]; exact hs
  have hu : ∀ i, ∀ v ∈ LinearMap.range (P i).mulVecLin, (P i).mulVecLin v = v := by
    rintro i _ ⟨x, rfl⟩
    change (P i).mulVec ((P i).mulVec x) = (P i).mulVec x
    rw [Matrix.mulVec_mulVec, (hp i).1]
  have h := stable_of_kernelCondition hk (he.le.trans hd) (fun i => (P i).mulVecLin)
    (fun i => LinearMap.range (P i).mulVecLin) (fun i v => ⟨v, rfl⟩)
    hu (stationary_preserves hp hst) hir hs'
  refine ⟨h, ?_⟩
  have hr := rank_radius h hs'
  rw [he] at hr
  exact hr

end SynchronousBinary.Tsirelson.FourSubspaces
