import SynchronousBinary.Tsirelson.PermuteChartDegree
import SynchronousBinary.Tsirelson.ArithmeticMinpoly
import SynchronousBinary.Tsirelson.ArithmeticSymmetry

/-! Descending the coefficient symmetry of Appendix A.2 to the real chart. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixA.InverseChart
open Permute _root_.SynchronousBinary.Tsirelson.Word
open scoped Classical
set_option maxHeartbeats 1250000

variable {n : ℕ} {x z : GapVector} {r : GapVector → Rigid.Site n → ℝ}
  {f : Option (Fin 8) → Rigid.Site n} {M R : GapVector → GapArray}
  (T : InverseChart r f M R x)

private theorem lift_selected (hz : z ∈ T.chart.U) {L : Subfield ℝ} {s : Rigid.Site n → L}
    (hs : ∀ i, (s i : ℝ) = r (T.params z) i)
    {u : ℝ} (hu : u ∈ Word.parameterField (invGaps z)) :
    ∃ v : L, (v : ℝ) = u ∧ v ∈ selectedField s (f none) (fun k => f (some k)) := by
  let K := selectedField s (f none) (fun k => f (some k))
  refine IntermediateField.adjoin_induction ℚ
    (p := fun u _ => ∃ v : L, (v : ℝ) = u ∧ v ∈ K) ?_ ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨i,rfl⟩
    refine ⟨(s (f (some i)) - s (f none))⁻¹,?_,K.inv_mem ?_⟩
    · simp only [Subfield.coe_inv,Subfield.coe_sub,hs,invGaps]
      exact congrArg Inv.inv (congrFun (T.right z hz) i)
    · exact Subfield.subset_closure (Set.mem_range_self i)
  · intro q
    exact ⟨q,by simp, by simp⟩
  · rintro _ _ _ _ ⟨a,rfl,ha⟩ ⟨b,rfl,hb⟩
    exact ⟨a+b,rfl,K.add_mem ha hb⟩
  · rintro _ _ ⟨a,rfl,ha⟩
    exact ⟨a⁻¹,rfl,K.inv_mem ha⟩
  · rintro _ _ _ _ ⟨a,rfl,ha⟩ ⟨b,rfl,hb⟩
    exact ⟨a*b,rfl,K.mul_mem ha hb⟩

theorem unused_equal (hz : z ∈ T.chart.U) (hi : AlgebraicIndependent ℚ z)
    (_hn : 40 ≤ n) (_hf : Function.Injective f) (c : Unused f → ℝ)
    (hc : ∀ i, c i ∈ Word.parameterField (invGaps z))
    (hl : (∑ i, c i * T.chart.unused z i) ∈ Word.parameterField (invGaps z)) :
    ∀ i j, c i = c j := by
  obtain ⟨L,s,hs,he,hfull⟩ := T.realFull hz hi
  choose a ha ha' using fun i => T.lift_selected hz hs (hc i)
  obtain ⟨b,hb,hb'⟩ := T.lift_selected hz hs hl
  have hsum : ∑ i : Unused f, a i * (s i - s (f none)) = b := by
    apply Subtype.ext
    change L.subtype (∑ i : Unused f, a i * (s i - s (f none))) = (b : ℝ)
    rw [hb,T.unused_eq,map_sum]
    apply Finset.sum_congr rfl
    intro k _
    change (a k : ℝ) * ((s k : ℝ) - s (f none)) = _
    rw [ha,hs,hs]
    rfl
  have h := unused_coefficients hfull he (f none) (fun k => f (some k))
    (fun i : Unused f => i.val) Subtype.val_injective
    (fun i hi => i.property ⟨none,hi⟩) (fun k i hi => i.property ⟨some k,hi⟩)
    a ha' (hsum.symm ▸ hb')
  intro i j
  rw [← ha i,← ha j,h i j]

end SynchronousBinary.Tsirelson.AppendixA.InverseChart
