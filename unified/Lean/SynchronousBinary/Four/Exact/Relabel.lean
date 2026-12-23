import SynchronousBinary.Four.Exact.Stationary

/-!
# Relabeling answers in a stationary tuple

We relabel after selecting an irreducible finite-dimensional maximizer.
The commutation relations change by signs of the edge coefficients.
This gives the size identity for every such block at generic weights.
-/
noncomputable section
namespace SynchronousBinary.FourExact
open Module LinearMap FourGraded

def edgeFlip (s : Fin 4 → Bool) : Fin 6 → Bool :=
  ![s 0 != s 1, s 0 != s 2, s 0 != s 3, s 1 != s 2, s 1 != s 3, s 2 != s 3]

def signedWeights (s : Fin 4 → Bool) (a : Fin 6 → ℝ) : Fin 6 → ℝ :=
  fun j => if edgeFlip s j then -a j else a j

open MvPolynomial in
lemma independent_signed {a : Fin 6 → ℝ} (ha : AlgebraicIndependent ℚ a) (s : Fin 4 → Bool) :
    AlgebraicIndependent ℚ (signedWeights s a) := by
  let F : MvPolynomial (Fin 6) ℚ →ₐ[ℚ] MvPolynomial (Fin 6) ℚ :=
    aeval (fun i => if edgeFlip s i then -X i else X i)
  have he : (aeval a).comp F = aeval (signedWeights s a) := by
    ext i
    by_cases h : edgeFlip s i <;> simp [F, signedWeights, h]
  have hinv : F.comp F = AlgHom.id ℚ _ := by
    ext i
    by_cases h : edgeFlip s i <;> simp [F, h]
  apply algebraicIndependent_iff.mpr
  intro p hp
  have hz : F p = 0 := (algebraicIndependent_iff.mp ha) _ (by
    rw [← he] at hp
    exact hp)
  have hid : F (F p) = p := DFunLike.congr_fun hinv p
  rw [hz, map_zero] at hid
  exact hid.symm

lemma signed_apply (s : Fin 4 → Bool) (a : Fin 6 → ℝ) (i j : Fin 4) :
    sixWeights (complexWeights (signedWeights s a)) i j =
      if s i = s j then sixWeights (complexWeights a) i j
      else -sixWeights (complexWeights a) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [sixWeights, complexWeights, signedWeights, edgeFlip, bne_iff_ne, ite_not] <;>
    split_ifs <;> simp_all

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def relabel (s : Fin 4 → Bool) (P : Fin 4 → End ℂ V) : Fin 4 → End ℂ V :=
  fun i => if s i then 1 - P i else P i

lemma idempotent_relabel {P : Fin 4 → End ℂ V} (hp : ∀ i, IsIdempotentElem (P i))
    (s : Fin 4 → Bool) : ∀ i, IsIdempotentElem (relabel s P i) := by
  intro i
  unfold relabel
  split
  · exact (hp i).one_sub
  · exact hp i

lemma Irreducible.relabel {P : Fin 4 → End ℂ V} (hi : Irreducible P)
    (s : Fin 4 → Bool) : Irreducible (relabel s P) := by
  intro Y hy
  apply hi
  intro i x hx
  have h := hy i x hx
  by_cases hs : s i
  · simpa [FourExact.relabel, hs] using Y.sub_mem hx h
  · simpa [FourExact.relabel, hs] using h

lemma Stationary.relabel {P : Fin 4 → End ℂ V} {a : Fin 6 → ℝ} (h : Stationary P a)
    (s : Fin 4 → Bool) : Stationary (relabel s P) (signedWeights s a) := by
  intro i
  let a' := complexWeights (signedWeights s a)
  let K := weighted (complexWeights a) P i
  let R (j : Fin 4) : End ℂ V := if s j then sixWeights a' i j • (1 : End ℂ V) else 0
  have he : weighted a' (FourExact.relabel s P) i =
      (if s i then -K else K) + ∑ j, R j := by
    unfold K weighted
    split <;> rename_i hi
    · rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      cases hj : s j <;>
        simp [FourExact.relabel, R, a', signed_apply, hi, hj, sub_eq_add_neg, add_comm]
    · rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      cases hj : s j <;>
        simp [FourExact.relabel, R, a', signed_apply, hi, hj, sub_eq_add_neg, add_comm]
  have hr : Commute (P i) (∑ j, R j) := by
    apply Commute.sum_right
    intro j _
    unfold R
    split
    · exact (Commute.one_right _).smul_right _
    · exact Commute.zero_right _
  have hc : Commute (P i) (weighted a' (FourExact.relabel s P) i) := by
    rw [he]
    exact Commute.add_right (by split; exact (h i).neg_right; exact h i) hr
  change Commute (if s i then 1 - P i else P i) _
  split
  · exact (Commute.one_left _).sub_left hc
  · exact hc

variable [FiniteDimensional ℂ V]

lemma trace_rank {p : End ℂ V} (hp : IsIdempotentElem p) :
    (LinearMap.trace ℂ V p).re = dimC (range p) := by
  rw [(LinearMap.IsIdempotentElem.isProj_range p hp).trace]
  simp [dimC]

lemma dimC_one_sub {p : End ℂ V} (hp : IsIdempotentElem p) :
    dimC (range (1 - p)) = dimC V - dimC (range p) := by
  rw [← trace_rank hp.one_sub, map_sub, Complex.sub_re, trace_rank hp, LinearMap.trace_one]
  simp [dimC]

/-- Rank alternative for an irreducible stationary tuple, without a
prescribed orientation of the four answers. -/
theorem rank_alternative {P : Fin 4 → End ℂ V} {a : Fin 6 → ℝ}
    (ha : AlgebraicIndependent ℚ a) (hp : ∀ i, IsIdempotentElem (P i))
    (hi : Irreducible P) (h : Stationary P a) :
    (∀ i, dimC (range (P i)) = dimC V / 2) ∨
      (∑ i, (dimC (range (P i)) - dimC V / 2)^2) = 1 := by
  classical
  by_cases hall : ∀ i, dimC (range (P i)) = dimC V / 2
  · exact Or.inl hall
  right
  let s : Fin 4 → Bool := fun i => decide (dimC V / 2 < dimC (range (P i)))
  let Q := relabel s P
  have he (i) : dimC (range (Q i)) =
      if dimC V / 2 < dimC (range (P i)) then dimC V - dimC (range (P i))
      else dimC (range (P i)) := by
    change dimC (range (if s i then 1 - P i else P i)) = _
    have hsi : s i = true ↔ dimC V / 2 < dimC (range (P i)) := decide_eq_true_iff
    by_cases ht : dimC V / 2 < dimC (range (P i))
    · rw [if_pos (hsi.mpr ht), if_pos ht, dimC_one_sub (hp i)]
    · rw [if_neg (mt hsi.mp ht), if_neg ht]
  have hlt : mass (ranges Q) < 2 * dimC V := by
    have hh : (∑ _ : Fin 4, dimC V / 2) = 2 * dimC V := by simp; ring
    rw [← hh]
    apply Finset.sum_lt_sum
    · intro i _
      change dimC (range (Q i)) ≤ _
      rw [he]
      split <;> linarith
    · obtain ⟨i,hi'⟩ := not_forall.mp hall
      refine ⟨i, Finset.mem_univ _, ?_⟩
      change dimC (range (Q i)) < _
      rw [he]
      split
      · linarith
      · exact lt_of_le_of_ne (by linarith) hi'
  have hr := (stationary_stable_of_independent (independent_signed ha s)
    (idempotent_relabel hp s) (hi.relabel s) (h.relabel s) hlt).2
  refine Eq.trans (Finset.sum_congr rfl ?_) hr
  intro i _
  change _ = (dimC (range (Q i)) - dimC V / 2)^2
  rw [he]
  split <;> ring

end SynchronousBinary.FourExact
