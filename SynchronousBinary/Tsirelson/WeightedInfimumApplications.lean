import SynchronousBinary.Tsirelson.WeightedInfimum
import SynchronousBinary.Tsirelson.WeightedTriangle
import SynchronousBinary.Tsirelson.Gaps

/-! Applications of finite-law separation to (5.1) and to the cycle objectives. -/
noncomputable section
namespace SynchronousBinary.Tsirelson
open Weighted
open scoped ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

/-- For some strictly positive parameter, (5.1) has a strict gap between the
two infima with all five laws finitely supported. -/
theorem pair_infimum_gap : ∃ t : ℝ, 0 < t ∧ FiniteInfimumGap (pairObjective t) := by
  obtain ⟨t,ht,hg⟩ := pair_finite_gap
  exact ⟨t,ht,strict_infimum_gap hg⟩

theorem five_cycle_infimum_gap_of_splitting (hs : PentagonSplitting) :
    FiniteInfimumGap (cycleObjective (fun _ : Fin 5 => 1)) :=
  strict_infimum_gap (five_cycle_gap_of_splitting hs)

namespace Weighted
variable {n : ℕ}

/-- The transfer criterion for every continuous objective on pair moments. -/
theorem transfer_iff_infima (w : Objective n) :
    (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (N : VonNeumannAlgebra H) (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ),
      τ 1 = 1 → (∀ x y, τ (x*y) = τ (y*x)) → (∀ x, τ (star x*x) = 0 → x = 0) →
      VonNeumannProjection.NormalOnPositive N τ →
      (∀ V, star V * V = (1 : N.toStarSubalgebra) → V * star V = 1) →
      ObjectiveTransfer N τ w) ↔ SameInfima w := by
  constructor
  · intro h L hne
    have hreal (m : Moments (Fin n)) (hm : m ∈ tracialPairs L) :
        ∃ p ∈ limitPairs L, w p ≤ w m := by
      obtain ⟨H,hN,hI,hC,N,τ,h₁,ht,hf,hno,hfin,X,hX,hL,hpm⟩ := hm
      obtain ⟨d,hd,Y,hY,hl,hc⟩ := h N τ h₁ ht hf hno hfin X hX
      refine ⟨_,⟨d,hd,Y,hY,fun i k => (hl i k).trans (hL i k),fun _ _ => rfl⟩,?_⟩
      rw [← show (fun i j => (τ (X i * X j)).re) = m from funext fun i => funext (hpm i)]
      exact hc
    obtain ⟨m,hm⟩ := hne
    obtain ⟨p,hp,_⟩ := hreal _ hm
    have hb := cost_bdd L w
    have hsub : w '' limitPairs L ⊆ w '' tracialPairs L := Set.image_mono (limit_in_tracial L)
    apply le_antisymm (csInf_le_csInf hb ⟨_,Set.mem_image_of_mem w hp⟩ hsub)
    apply le_csInf ⟨_, Set.mem_image_of_mem w hm⟩
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨b,hb',hba⟩ := hreal _ ha
    exact (csInf_le (hb.mono hsub) (Set.mem_image_of_mem w hb')).trans hba
  · intro h H _ _ _ N τ h₁ ht hf hno hfin
    by_contra hn
    obtain ⟨L,_,hne,_,hg⟩ := strict_infimum_gap (finite_gap N τ h₁ ht hf hno hfin w hn)
    exact hg.ne (h L hne)

/-- Lemma 4.1 in the variational formulation. Equality of the two infima for
all realizable laws is equivalent to the absence of a strict finite-law gap. -/
theorem same_infima_iff (w : Objective n) : SameInfima w ↔ ¬ FiniteInfimumGap w := by
  constructor
  · rintro he ⟨L,_,hn,_,hg⟩
    exact hg.ne (he L hn)
  intro hn
  apply (transfer_iff_infima _).mp
  intro H _ _ _ N τ h₁ ht hf hno hfin
  by_contra h
  exact hn (strict_infimum_gap (finite_gap N τ h₁ ht hf hno hfin w h))

variable [NeZero n]

/-- Passage between the exact trial and infimum formulations of cycle comparison. -/
theorem cycle_infimum_iff (w : Fin n → ℝ) :
    CycleTransfer w ↔ SameInfima (cycleObjective w) :=
  transfer_iff_infima (cycleObjective w)

theorem cycle_infimum_classification (horn : HornPair) (h5 : ¬ C)
    (hn : 3 ≤ n) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    (SameInfima (cycleObjective w) ↔ n = 3 ∨ Even n) ∧
    (n ≠ 3 → Odd n → FiniteInfimumGap (cycleObjective w)) := by
  obtain ⟨he,hg⟩ := cycle_classification horn h5 hn w hw
  exact ⟨(cycle_infimum_iff w).symm.trans he, fun h o => strict_infimum_gap (hg h o)⟩

end Weighted
end SynchronousBinary.Tsirelson
