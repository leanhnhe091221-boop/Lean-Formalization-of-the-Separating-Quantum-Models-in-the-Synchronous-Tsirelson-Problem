import SynchronousBinary.Tsirelson.ThresholdPacket
import SynchronousBinary.Tsirelson.ThresholdAmplify

/-! The tensor sample mean has variance divided by the number of copies. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
namespace SynchronousBinary.Tsirelson.Threshold
open Weighted Matrix
open scoped ComplexOrder

open TracialUltrapower
namespace Copies
variable {D : Model} {s : Atoms D.A} {n : ℕ} (C : Copies D s n) [NeZero n]

theorem mean_variance {a : D.A} (ha : D.tr a = 0) :
    C.B.tr (star (C.mean a) * C.mean a) = (n:ℂ)⁻¹ * D.tr (star a * a) := by
  have h (i : Fin n) : (∑ j, C.B.tr (star (C.e i a) * C.e j a)) = D.tr (star a * a) := by
    rw [Finset.sum_eq_single i]
    · rw [← map_star, ← map_mul, C.pres]
    · intro j _ h
      rw [← map_star, C.pair _ _ h.symm, ha, mul_zero]
    · simp
  have hsum : C.B.tr ((∑ i, star (C.e i a)) * ∑ j, C.e j a) =
      (n:ℂ) * D.tr (star a * a) := by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, map_sum, h, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  simp only [mean, star_smul, star_inv₀, star_natCast, star_sum, smul_mul_assoc, mul_smul_comm,
    map_smul, hsum, smul_eq_mul]
  rw [← mul_assoc ((n:ℂ)⁻¹) (n:ℂ), inv_mul_cancel₀
    (by exact_mod_cast NeZero.ne n : (n:ℂ) ≠ 0), one_mul]

theorem mean_twoNorm {a : D.A} (ha : D.tr a = 0) :
    ‖C.B.tr.toPreGNS (C.mean a)‖ = Real.sqrt ((n:ℝ)⁻¹ * (D.tr (star a * a)).re) := by
  rw [PositiveLinearMap.preGNS_norm_def, PositiveLinearMap.ofPreGNS_toPreGNS, C.mean_variance ha]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

theorem mean_contract (a : D.A) :
    ‖C.B.tr.toPreGNS (C.mean a)‖ ≤ ‖a‖ := by
  rw [mean, map_smul, map_sum, norm_smul, norm_inv, Complex.norm_natCast]
  rw [inv_mul_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n) : 0 < (n:ℝ))]
  refine (norm_sum_le _ _).trans ?_
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      (D.norm₂_preserved C.B (C.e i) (C.pres i) a).le.trans (traceTwoNorm_le D.tr D.unit a))

def into : D.A →⋆ₐ[ℂ] (C.B.amp (Idx n)).A := C.B.embed (E := D)
  (fun i : Idx n => C.e (foldIdx i))

def constDiag : C.B.A →⋆ₐ[ℂ] (C.B.amp (Idx n)).A :=
  C.B.embed (E := C.B) (fun _ : Idx n => StarAlgHom.id ℂ C.B.A)

lemma into_tr (a : D.A) : (C.B.amp (Idx n)).tr (C.into a) = D.tr a :=
  C.B.embed_trace (E := D) _ (fun i => C.pres (foldIdx i)) a

lemma constDiag_tr (a : C.B.A) : (C.B.amp (Idx n)).tr (C.constDiag a) = C.B.tr a :=
  C.B.embed_trace (E := C.B) (fun _ : Idx n => StarAlgHom.id ℂ C.B.A) (fun _ _ => rfl) a

lemma norm_error {a : D.A} (ha : D.tr a = 0) :
    ‖(C.B.amp (Idx n)).tr.toPreGNS (C.into a - (C.into s.eval - C.constDiag (C.mean s.eval)))‖ ≤
      2 * ‖s.eval - a‖ + Real.sqrt ((n:ℝ)⁻¹ * (D.tr (star a * a)).re) := by
  have hsub : C.mean (s.eval - a) = C.mean s.eval - C.mean a := by
    simp only [mean, map_sub, Finset.sum_sub_distrib, smul_sub]
  have id : C.into a - (C.into s.eval - C.constDiag (C.mean s.eval)) =
      - C.into (s.eval - a) + C.constDiag (C.mean (s.eval - a)) + C.constDiag (C.mean a) := by
    rw [hsub, map_sub, map_sub]
    abel
  rw [id, map_add, map_add, map_neg, two_mul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_neg, D.norm₂_preserved _ _ C.into_tr]
    exact traceTwoNorm_le D.tr D.unit _
  · rw [C.B.norm₂_preserved _ _ C.constDiag_tr]
    exact C.mean_contract _
  · rw [C.B.norm₂_preserved _ _ C.constDiag_tr, C.mean_twoNorm ha]

theorem approximate (L : ℕ) (hL : 0 < L) {R : ℝ} (hb : ∀ j, |s.loc j| ≤ R) (hr : 2*R ≤ L)
    {a : D.A} (ha : D.tr a = 0) :
    ∃ Q : Fin L × Fin 4 → (C.B.amp (Idx n)).A,
      (∀ j, IsStarProjection (Q j)) ∧ (∀ j, (C.B.amp (Idx n)).tr (Q j) = 1/2) ∧
      ‖(C.B.amp (Idx n)).tr.toPreGNS (C.into a - ∑ j, (Q j - (1/2:ℂ) • 1))‖ ≤
        2 * ‖s.eval - a‖ + Real.sqrt ((n:ℝ)⁻¹ * (D.tr (star a * a)).re) := by
  obtain ⟨P, hp, ht, hs⟩ := C.packet L hL hb hr
  let φ := C.B.matrixIso (Idx n)
  refine ⟨fun j => φ (P j), fun j => (hp j).map φ, ?_, ?_⟩
  · intro j
    rw [C.B.ampTrace, ht, map_smul, C.B.unit]
    simp only [Idx, Fintype.card_sum, Fintype.card_fin, Nat.cast_add, smul_eq_mul, mul_one]
    have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
    rw [← two_mul]
    field_simp
  · have e : (∑ j, (φ (P j) - (1/2:ℂ) • 1)) = C.into s.eval - C.constDiag (C.mean s.eval) := by
      have h := congrArg φ hs
      rw [← diagonal_sub] at h
      simp only [map_sum, map_sub, map_smul, map_one] at h
      exact h
    rw [e]
    exact C.norm_error ha

end Copies
end SynchronousBinary.Tsirelson.Threshold
