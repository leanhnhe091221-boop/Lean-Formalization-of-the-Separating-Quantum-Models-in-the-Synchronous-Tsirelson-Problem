import SynchronousBinary.Shared.Traces.TracialWordDefinitions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.FunProp

/-! Compactness of the full word-state space in the product topology. -/
noncomputable section
namespace SynchronousBinary.TracialWords
variable {ι : Type*}

theorem pairing_continuous (p q : WordPolynomial ι) : Continuous (fun f => pairing f p q) := by
  unfold pairing Finsupp.sum
  fun_prop

theorem wordState_iff (f : List ι → ℂ) : IsTracialWordState f ↔
    f []=1 ∧ (∀ w, f w.reverse=star (f w)) ∧
    (∀ u v, f (u++v)=f (v++u)) ∧
    (∀ u v i, f (u++[i,i]++v)=f (u++[i]++v)) ∧
    (∀ p : WordPolynomial ι, 0 ≤ (pairing f p p).re) ∧
    (∀ w, ‖f w‖ ≤ 1) := by
  constructor
  · intro h
    exact ⟨h.normalized,h.reverse,h.cyclic,h.projection,h.positive,h.bounded⟩
  · rintro ⟨hn,hr,hc,hp,hpos,hb⟩
    exact ⟨hn,hr,hc,hp,hpos,hb⟩

theorem wordState_isClosed : IsClosed {f : List ι → ℂ | IsTracialWordState f} := by
  simp only [wordState_iff,Set.ofPred_and,Set.ofPred_forall]
  apply IsClosed.inter (isClosed_eq (continuous_apply []) continuous_const)
  apply IsClosed.inter
    (isClosed_iInter fun w => isClosed_eq (continuous_apply w.reverse) ((continuous_apply w).star))
  apply IsClosed.inter
    (isClosed_iInter fun u => isClosed_iInter fun v =>
      isClosed_eq (continuous_apply (u++v)) (continuous_apply (v++u)))
  apply IsClosed.inter
    (isClosed_iInter fun u => isClosed_iInter fun v => isClosed_iInter fun i =>
      isClosed_eq (continuous_apply (u++[i,i]++v)) (continuous_apply (u++[i]++v)))
  exact (isClosed_iInter fun p => isClosed_le continuous_const
    (Complex.continuous_re.comp (pairing_continuous p p))).inter
    (isClosed_iInter fun w => isClosed_le ((continuous_apply w).norm) continuous_const)

theorem wordState_isCompact : IsCompact {f : List ι → ℂ | IsTracialWordState f} := by
  apply (isCompact_pi_infinite (fun _ : List ι => isCompact_closedBall (0 : ℂ) 1)).of_isClosed_subset
    wordState_isClosed
  intro f hf w
  simpa using hf.bounded w

end SynchronousBinary.TracialWords
