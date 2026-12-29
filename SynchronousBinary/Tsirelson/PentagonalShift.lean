import SynchronousBinary.Tsirelson.PentagonalSimilarity
import SynchronousBinary.Tsirelson.SymmetryLaw

/-! Scalar changes of all six coefficients in §§13,16 and B.3. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
namespace SynchronousBinary.Tsirelson.AppendixB

open Band

def subtractMean (c : Edges) : Edges := fun i j => c i j - meanCross c
theorem mean_sub (c : Edges) : meanCross (subtractMean c) = 0 := by
  simp only [subtractMean,meanCross]
  ring
theorem leftCross_sub (c : Edges) : leftCross (subtractMean c) = leftCross c := by
  simp only [leftCross,subtractMean]
  ring
theorem rightCross_sub (c : Edges) : rightCross (subtractMean c) = rightCross c := by
  simp only [rightCross,subtractMean]
  ring
theorem mixedCross_sub (c : Edges) : mixedCross (subtractMean c) = mixedCross c := by
  simp only [mixedCross,subtractMean]
  ring
theorem leftEdge_sub (c : Edges) : leftEdge (subtractMean c) = leftEdge c := by
  simp only [leftEdge,mean_sub,subtractMean]
  ring
theorem rightEdge_sub (c : Edges) : rightEdge (subtractMean c) = rightEdge c := by
  simp only [rightEdge,mean_sub,subtractMean]
  ring

theorem KPhys_sub (c : Edges) : KPhys 2 (subtractMean c) = KPhys 2 c := by
  simp only [KPhys,leftCross_sub,rightCross_sub,mixedCross_sub,leftEdge_sub,rightEdge_sub]

theorem mPhys_sub (c : Edges) (X : Phys) : mPhys 2 (subtractMean c) X = mPhys 2 c X := by
  simp only [mPhys,leftCross_sub,rightCross_sub,mixedCross_sub,leftEdge_sub,rightEdge_sub]

theorem subtractMean_symm {c : Edges} (hc : ∀ i j, c i j = c j i) (i j : Fin 4) :
    subtractMean c i j = subtractMean c j i := by
  unfold subtractMean
  rw [hc i j]

theorem reflectionCost_center (c : Edges) (z : System) :
    reflectionCost (subtractMean c) z = reflectionCost c z -
      meanCross c * (z.2.trace ((∑ i, reflection z i)^2)).re / 2 := by
  simp only [reflectionCost,subtractMean,sub_mul,Finset.sum_sub_distrib,pow_two,
    Finset.sum_mul,Finset.mul_sum,map_sum,Complex.re_sum]
  rw [Finset.sum_comm (f := fun i j => meanCross c * (z.2.trace (reflection z i * reflection z j)).re)]
  ring

theorem reflectionTransfer_center {c : Edges} (h : ReflectionTransfer c) :
    ReflectionTransfer (subtractMean c) := by
  intro z
  obtain ⟨w,hw,hl,hm,hv⟩ := h z
  refine ⟨w,hw,hl,hm,?_⟩
  rw [reflectionCost_center,reflectionCost_center,hm]
  exact sub_le_sub hv le_rfl

end SynchronousBinary.Tsirelson.AppendixB
