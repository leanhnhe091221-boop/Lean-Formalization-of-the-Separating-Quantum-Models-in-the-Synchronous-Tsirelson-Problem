import SynchronousBinary.Tsirelson.UnbalancedFaceSum
import SynchronousBinary.Tsirelson.BalancedCurve
import SynchronousBinary.Tsirelson.RigidClassification

/-! A direct obstruction to irrational scalar sums of four projections,
including in infinite-dimensional realizations. The two reflection orbits
terminate at endpoints, giving an integer multiple of the shift. -/
noncomputable section
namespace SynchronousBinary.Tsirelson

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
open Rigid

lemma equal_pair_shift {X Y : Set ℝ} {b : ℝ} (h : Orbit X Y Outer Outer b)
    (hne : X.Nonempty) : ∃ d : ℕ, 0 < d ∧ (d:ℝ) * b = 4 := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨k,hk,he⟩ := h.stop hx
  obtain ⟨l,hl,hf⟩ := h.swap.stop ((h.paired x).mp hx)
  rw [ite_self] at he hf
  let d := k+l-1
  have hd : 0 < d := by dsimp [d]; omega
  have hc : (d : ℝ) = k+l-1 := by
    dsimp [d]; rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have hp := mul_pos (Nat.cast_pos.mpr hd) h.pos
  refine ⟨d,hd,?_⟩
  rw [hc] at hp ⊢
  rcases he with he | he <;> rcases hf with hf | hf <;> linarith only [hp,he,hf]

theorem four_scalar_shift {A : Type*} [CStarAlgebra A] [Nontrivial A]
    (P : Fin 4 → A) (hp : ∀ i, IsStarProjection (P i))
    {t : ℝ} (ht : 0 < t) (he : ∑ i, P i = (2+t) • (1 : A)) :
    ∃ d : ℕ, 0 < d ∧ t = 2/(d:ℝ) := by
  let S (i : Fin 4) := P i + P i - 1
  have hs (i : Fin 4) : IsSelfAdjoint (S i) :=
    ((hp i).isSelfAdjoint.add (hp i).isSelfAdjoint).sub (IsSelfAdjoint.one _)
  have hsq (i : Fin 4) : S i * S i = 1 := by
    simp only [S,sub_mul,add_mul,mul_sub,mul_add,one_mul,mul_one,(hp i).isIdempotentElem.eq]
    abel
  have hr (i j : Fin 4) : Reflects (spectrum ℝ (S i + S j)) Outer := by
    intro x hx
    exact or_assoc.mpr (spectrum_reflect_equal (hs i) (hs j) (hsq i) (hsq j) hx)
  have he' : (S 0 + S 1) + (S 2 + S 3) = (2*t) • (1 : A) := by
    calc
      _ = (2:ℝ) • (∑ i, P i) - (4:ℝ) • (1 : A) := by
        simp only [S, Fin.sum_univ_four]
        module
      _ = _ := by rw [he]; module
  have orbit := spectral_orbit (by positivity) he' (hr 0 1) (hr 2 3)
  obtain ⟨d,hd,h⟩ := equal_pair_shift orbit
    (ContinuousFunctionalCalculus.spectrum_nonempty _ ((hs 0).add (hs 1)))
  refine ⟨d,hd,(eq_div_iff (by positivity : (d:ℝ) ≠ 0)).mpr ?_⟩
  linarith only [h]

theorem scalar_moments_shift {m : Moments (Fin 4)} (hm : m ∈ D 4)
    {t : ℝ} (ht : 0 < t) (hd : ∑ i, m i i = 2 + t)
    (hs : ∑ i, ∑ j, m i j = (2+t)^2) :
    ∃ d : ℕ, 0 < d ∧ t = 2/(d:ℝ) := by
  obtain ⟨R⟩ := hm
  let _ : Nontrivial R.algebra.toStarSubalgebra := by
    refine ⟨1, 0, fun he => one_ne_zero (α := ℂ) ?_⟩
    exact R.normalized.symm.trans ((congrArg R.trace he).trans (map_zero R.trace))
  apply four_scalar_shift R.projections R.isProjection ht
  rw [scalar_sum_of_variance_zero R hd hs,Complex.coe_smul]

/-- Corollary 3.4. The scalar-sum face construction and spectral
reflections suffice without any assumption on the classification of
extreme points, exact finite-dimensionality, or quantifier elimination. -/
theorem corollary_3_4 : ¬ SemialgebraicIn fourCoordinates (D 4) := by
  refine nonsemialgebraic_of_scalar_sums ?_ (fun _ hd => four_scalar_sum_moments hd)
  intro t ht hi hm
  obtain ⟨d,_,he⟩ := scalar_moments_shift hm ht
    (by rw [uniformFourMoments_diag]; ring) (by rw [uniformFourMoments_total]; ring)
  exact hi ⟨2/(d:ℚ),by push_cast; exact he.symm⟩

end SynchronousBinary.Tsirelson
