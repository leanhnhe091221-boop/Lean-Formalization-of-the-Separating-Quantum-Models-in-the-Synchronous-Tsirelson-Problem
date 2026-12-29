import SynchronousBinary.Tsirelson.ThresholdChart
import SynchronousBinary.Tsirelson.AppendixAChart
/-! Reindexing all the positive gaps and transporting separation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
namespace SynchronousBinary.Tsirelson.Threshold
open Filter _root_.SynchronousBinary.Tsirelson.Word
open scoped Topology
namespace Physical

open AppendixA ScalarTrace
open scoped Classical
variable {n : ℕ} {f : Option (Fin 8) → Rigid.Site n}

def place (f : Option (Fin 8) → Rigid.Site n) :
    Option (Fin 8 ⊕ Unused f) → Rigid.Site n
  | none => f none
  | some (.inl i) => f (some i)
  | some (.inr i) => i.val

lemma place_bijective (hf : Function.Injective f) : Function.Bijective (place f) := by
  constructor
  · rintro (_|(a|i)) (_|(b|j)) h
    · rfl
    · exact False.elim (Option.some_ne_none b (hf h).symm)
    · exact False.elim (j.property ⟨none,h⟩)
    · exact False.elim (Option.some_ne_none a (hf h))
    · exact congrArg some (congrArg Sum.inl (Option.some.inj (hf h)))
    · exact False.elim (j.property ⟨some a,h⟩)
    · exact False.elim (i.property ⟨none,h.symm⟩)
    · exact False.elim (i.property ⟨some b,h.symm⟩)
    · exact congrArg some (congrArg Sum.inr (Subtype.ext h))
  intro a
  by_cases ha : a ∈ Set.range f
  · obtain ⟨(_|i),rfl⟩ := ha
    · exact ⟨none,rfl⟩
    · exact ⟨some (.inl i),rfl⟩
  · exact ⟨some (.inr ⟨a,ha⟩),rfl⟩

def allSites (hf : Function.Injective f) : Option (Fin 8 ⊕ Unused f) ≃ Rigid.Site n :=
  Equiv.ofBijective (place f) (place_bijective hf)

variable {x : GapVector} {r : GapVector → Rigid.Site n → ℝ} {M R : GapVector → GapArray}
  (A : InverseChart r f M R x) (hf : Function.Injective f)

lemma costs_place {y : GapVector} (hy : y ∈ A.chart.U)
    (i : Option (Fin 8 ⊕ Unused f)) :
    withRoot 0 (costs A.chart y) i =
      r (A.params y) (allSites hf i) - r (A.params y) (allSites hf none) := by
  rcases i with (_|i|j)
  · exact (sub_self _).symm
  · exact (congrFun (A.right y hy) i).symm
  · change A.chart.unused y j = _
    rw [A.unused_eq]
    rfl

include hf in
lemma separated {y : GapVector} (hy : y ∈ A.chart.U) :
    Shift.Separated (costs A.chart y) := by
  have hs := (A.good y hy).2.1
  have hi := (allSites hf).injective
  constructor
  · intro a b hab
    rw [costs_place A hf hy,costs_place A hf hy] at hab
    exact hi (hs.1 (sub_left_inj.mp hab))
  intro a b k l hab he
  simp only [costs_place A hf hy, sub_sub_sub_cancel_right] at he
  have hkl : allSites hf k ≠ allSites hf l := by
    intro eq
    rw [eq,sub_self] at he
    exact hab (hi (hs.1 (sub_eq_zero.mp he)))
  obtain ⟨h₁,h₂⟩ := hs.2 _ _ _ _ (hi.ne hab) hkl he
  exact ⟨hi h₁,hi h₂⟩

end Physical
end SynchronousBinary.Tsirelson.Threshold
