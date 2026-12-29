import SynchronousBinary.Tsirelson.ContrastAssembly
import SynchronousBinary.Tsirelson.PentagonConsequences
import SynchronousBinary.Tsirelson.SpectralInfima

/-! The finite four-projection spectral obstruction is valid throughout
the sign-test box, in particular at its rational center. -/
noncomputable section
namespace SynchronousBinary.Tsirelson
open AppendixB
set_option maxHeartbeats 1200000

theorem not_reflection_of_box {K : Moments (Fin 4)} (hK : ∀ i j, K i j = K j i)
    (hc : CentralEnclosure K) : ¬ Band.ReflectionTransfer K := by
  intro ht
  obtain ⟨u,hu,hmono,hpoly,hn,hsgn⟩ := finite_sign_test (upperSix K) hc
  obtain ⟨M,sym,hd,h⟩ := Dual.Clusters.physical_cluster_variation K hK u hu hmono hpoly hn ht
  apply not_C
  refine cycle_of_clusters M sym ?_ h
  intro i
  rw [hd]
  exact lt_trans (hsgn i).1 (by norm_num)

private def midTable : Moments (Fin 4) :=
  let v := fun i => (centralMid i : ℝ) / scale
  ![![0,v 0,v 1,v 2],![v 0,0,v 3,v 4],![v 1,v 3,0,v 5],![v 2,v 4,v 5,0]]

private theorem midTable_symm (i j : Fin 4) : midTable i j = midTable j i := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem midTable_box : CentralEnclosure midTable := by
  have e : upperSix midTable = fun i => (centralMid i : ℝ) / scale := by
    funext i
    fin_cases i <;> rfl
  intro i
  rw [e,div_mul_cancel₀ _ (by norm_num [scale]),sub_self,abs_zero]
  positivity

/-- §18.2. A rational polynomial spectral test of degree at least three. -/
theorem spectral_test :
    ∃ (q : Polynomial ℚ) (c : UpperEntry (Fin 4) → ℚ), 3 ≤ q.natDegree ∧
      sInf (tracialSpectralValues q c) < sInf (matrixSpectralValues q c) :=
  Band.strict_test_of_failure (not_reflection_of_box midTable_symm midTable_box)

end SynchronousBinary.Tsirelson
