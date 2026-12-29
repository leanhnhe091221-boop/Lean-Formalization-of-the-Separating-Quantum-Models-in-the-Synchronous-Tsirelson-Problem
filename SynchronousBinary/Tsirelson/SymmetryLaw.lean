import SynchronousBinary.Tsirelson.BandFace

/-! §16.1. Remove the linear terms in the projection objective by changing
variables to symmetries. The law is an actual spectral measure. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
namespace SynchronousBinary.Tsirelson.Band
open scoped ComplexOrder CStarAlgebra
open MeasureTheory VonNeumannOrder

def reflection (z : System) (i : Fin 4) : z.2.algebra.toStarSubalgebra :=
  z.2.projections i + z.2.projections i - 1

theorem reflection_spec (z : System) (i : Fin 4) :
    IsSelfAdjoint (reflection z i) ∧ reflection z i * reflection z i = 1 := by
  have hp := (z.2.isProjection i).isSelfAdjoint
  refine ⟨(hp.add hp).sub (by simp [IsSelfAdjoint]), ?_⟩
  simp only [reflection, sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one,
    (z.2.isProjection i).isIdempotentElem.eq]
  abel

theorem reflection_moments (z : System) (k : ℕ) :
    (z.2.trace ((∑ i, reflection z i)^k)).re = ∫ x, ((x:ℝ)+x-4)^k ∂law z := by
  have hs := (sum_nonneg z).isSelfAdjoint
  have he : (∑ i, reflection z i) = sumOp z + sumOp z - 4 := by
    simp [reflection, Finset.sum_sub_distrib, Finset.sum_add_distrib, sumOp]
  rw [he, law_cfc z (f := fun x : ℝ => (x+x-4)^k) (by fun_prop),
      cfc_pow (fun x : ℝ => x+x-4) _ _ (by fun_prop) hs,
      cfc_sub (fun x : ℝ => x+x) (fun _ => 4), cfc_const _ _ hs,
      cfc_add (sumOp z) (fun x : ℝ => x) (fun x : ℝ => x), cfc_id' _ _ hs, map_ofNat]

def reflectionCost (K : Moments (Fin 4)) (z : System) : ℝ :=
  (∑ i, ∑ j, K i j * (z.2.trace (reflection z i * reflection z j)).re) / 2

def cancelField (K : Moments (Fin 4)) (i : Fin 4) : ℝ :=
  -((∑ j, K i j) + (∑ j, K j i))/2

theorem reflection_cost (K : Moments (Fin 4)) (z : System) :
    reflectionCost K z = 2 * cost K (cancelField K) z + (∑ i, ∑ j, K i j)/2 := by
  let p (i : Fin 4) := (z.2.trace (z.2.projections i)).re
  have h (i j : Fin 4) :
      (z.2.trace (reflection z i * reflection z j)).re =
        4*(z.2.trace (z.2.projections i*z.2.projections j)).re - 2*p i - 2*p j + 1 := by
    simp only [reflection, sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one,
      map_add, map_sub, z.2.normalized, Complex.add_re, Complex.sub_re, Complex.one_re,p]
    ring
  have aux : (∑ i, cancelField K i * p i) =
      -((∑ i, ∑ j, K i j * p i) + (∑ i, ∑ j, K i j * p j))/2 := by
    rw [Finset.sum_comm (f := fun i j => K i j * p j), ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [cancelField, ← Finset.sum_mul]
    ring
  unfold reflectionCost cost
  simp_rw [h]
  rw [aux]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_one,
    show ∀ a b : ℝ, a*(4*b) = 4*(a*b) from fun a b => by ring,
    show ∀ a b : ℝ, a*(2*b) = 2*(a*b) from fun a b => by ring, ← Finset.mul_sum]
  ring

def ReflectionTransfer (K : Moments (Fin 4)) : Prop :=
  ∀ z : System, ∃ w ∈ matrixLimits, law w = law z ∧
    (∀ k : ℕ, (w.2.trace ((∑ i, reflection w i)^k)).re =
      (z.2.trace ((∑ i, reflection z i)^k)).re) ∧ reflectionCost K w ≤ reflectionCost K z

theorem reflection_transfer {K : Moments (Fin 4)} (ht : BlockTransfers K) :
    ReflectionTransfer K := by
  intro z
  obtain ⟨w,hw,hl,_,hc⟩ := four_of_block_transfers ht (cancelField K) z
  refine ⟨w, hw, hl, fun k => ?_, ?_⟩
  · rw [reflection_moments, reflection_moments, hl]
  · rw [reflection_cost, reflection_cost]
    linarith

end SynchronousBinary.Tsirelson.Band
