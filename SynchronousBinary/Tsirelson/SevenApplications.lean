import SynchronousBinary.Tsirelson.FourWitness
import SynchronousBinary.Tsirelson.MainTheorems

/-! The three game and correlation corollaries of v3 §7. The quantum values
are suprema over the full models, including strategies which need not agree
on equal questions. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace SynchronousBinary.Tsirelson
open Binary

/-- Corollary 7.2. Symmetric rational acceptance, a strict gap and commuting
value strictly below one. The diagonal is exact equality of the answers. -/
theorem corollary_7_2 :
    ∃ g : Rule (Fin 5), Valid g ∧ SynchronousRule g ∧ GameGap g :=
  five_game_of_failure not_E_five

/-- Corollary 7.6. The intermediate model uses completed Hilbert tensor
products. The last two inclusions have separate three-synchronous witnesses. -/
theorem corollary_7_6 :
    Q (Fin 4) ⊂ Qs (Fin 4) ∧ Qs (Fin 4) ⊂ Qa (Fin 4) ∧ Qa (Fin 4) ⊂ Qc (Fin 4) ∧
      (∃ p ∈ Qa (Fin 4), p ∉ Qs (Fin 4) ∧ ThreeSynchronous p) ∧
      (∃ p ∈ Qc (Fin 4), p ∉ Qa (Fin 4) ∧ ThreeSynchronous p) := by
  obtain ⟨p,hp,hn,hs⟩ := middle_witness four_sync_finite
  obtain ⟨q,hq,hm,ht⟩ := closing_witness Threshold.Physical.physical_input_five
  exact ⟨finite_strict_spatial,⟨qs_subset_qa,fun h => hn (h hp)⟩,
    ⟨qa_subset_qc,fun h => hm (h hq)⟩,⟨p,hp,hn,hs⟩,⟨q,hq,hm,ht⟩⟩

/-- Corollary 7.7. The rational Bell coefficients are the acceptance
probabilities divided by sixteen. The separating point is the commuting
three-synchronous witness from Corollary 7.6. -/
theorem corollary_7_7 :
    ∃ (p : Table (Fin 4)) (c g : Rule (Fin 4)), p ∈ Qc (Fin 4) ∧
      ThreeSynchronous p ∧ (∀ i j a b, 0 < g i j a b ∧ g i j a b < 1) ∧
      (∀ q, score c q = win g q) ∧ value g (Qa (Fin 4)) < score c p ∧ GameGap g := by
  obtain ⟨p,hp,hn,hs⟩ := corollary_7_6.2.2.2.2
  obtain ⟨g,hg,hv,hgap⟩ := game_of_separation hp hn
  let c : Rule (Fin 4) := fun i j a b => g i j a b / 16
  have he (q) : score c q = win g q := by
    unfold win score
    simp only [c,Rat.cast_div,Rat.cast_ofNat,div_mul_eq_mul_div,
      ← Finset.sum_div,Fintype.card_fin]
    norm_num
  exact ⟨p,c,g,hp,hs,hg,he,hgap.trans_eq (he p).symm,hv⟩

end SynchronousBinary.Tsirelson
