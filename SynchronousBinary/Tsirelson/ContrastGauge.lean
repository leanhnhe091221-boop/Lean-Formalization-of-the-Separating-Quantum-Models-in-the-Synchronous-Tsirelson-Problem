import SynchronousBinary.Tsirelson.ContrastScore
import SynchronousBinary.Tsirelson.PhysicalReal

/-! Simultaneous infinitesimal conjugation preserves the second-order
constraint and the objective. The value after subtracting the multiplier
is therefore intrinsic on commuting velocity sums. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band.Contrast
open Matrix Response
set_option maxHeartbeats 1400000
variable {d n : ℕ}

def rotV (J D P : Mat d) := bracket J D + P
def rotA (J D P Z : Mat d) := bracket J (bracket J D) + (bracket J P + bracket J P) + Z

theorem rotV_add (J D T P L : Mat d) :
    rotV J D P + rotV J T L = rotV J (D+T) (P+L) := by
  simp only [rotV,bracket,mul_add,add_mul]
  abel

theorem rotV_sub (J D T P L : Mat d) :
    rotV J D P - rotV J T L = rotV J (D-T) (P-L) := by
  simp only [rotV,bracket,mul_sub,sub_mul]
  abel

theorem rotA_add (J D T P L Z A : Mat d) :
    rotA J D P Z + rotA J T L A = rotA J (D+T) (P+L) (Z+A) := by
  unfold rotA bracket
  noncomm_ring

theorem rotA_sub (J D T P L Z A : Mat d) :
    rotA J D P Z - rotA J T L A = rotA J (D-T) (P-L) (Z-A) := by
  unfold rotA bracket
  noncomm_ring

theorem rot_square {S V A : Mat d} (hs : S*S = 1) (hv : anti S V = 0)
    (ha : anti S A + (V*V + V*V) = 0) (J : Mat d) :
    anti S (rotV J S V) = 0 ∧
      anti S (rotA J S V A) + (rotV J S V * rotV J S V + rotV J S V * rotV J S V) = 0 := by
  constructor
  · have he : anti S (rotV J S V) = bracket J (S*S) + anti S V := by
      unfold rotV bracket anti
      noncomm_ring
    rw [he,hs,hv]
    simp [bracket]
  · have he : anti S (rotA J S V A) + (rotV J S V * rotV J S V + rotV J S V * rotV J S V) =
        rotA J (S*S) (anti S V) (anti S A + (V*V + V*V)) := by
      unfold rotA rotV anti bracket
      noncomm_ring
    rw [he,ha,hv,hs]
    simp [rotA,bracket]

def secondPair (S T V W A B : Mat d) :=
  trace (S*B) + trace (A*T) + 2 * trace (V*W)

theorem spin_pair (J S T V W A B : Mat d) :
    secondPair S T (rotV J S V) (rotV J T W) (rotA J S V A) (rotA J T W B) =
      secondPair S T V W A B := by
  have H := trace_mixed (Matrix.traceLinearMap (Fin d) ℝ ℝ) Matrix.trace_mul_comm
  have h₁ := H J S (bracket J T)
  have h₂ := H J (bracket J S) T
  have h₃ := H J V T
  have h₄ := H J S W
  simp only [traceLinearMap_apply] at h₁ h₂ h₃ h₄
  simp only [secondPair,rotV,rotA,add_mul,mul_add,trace_add]
  linarith

theorem hess_pairs (c : Edges) (D B T R P Q L N Z W A C : Mat d) :
    diff c D B T R Z W A C + 2 * quad c P Q L N =
    leftEdge c / 2 * secondPair D D P P Z Z +
      rightEdge c / 2 * secondPair B B Q Q W W +
      leftCross c * secondPair T (D+B) L (P+Q) A (Z+W) +
      rightCross c * secondPair R (D+B) N (P+Q) C (Z+W) +
      mixedCross c * secondPair T R L N A C +
      meanCross c / 2 * secondPair (D+B) (D+B) (P+Q) (P+Q) (Z+W) (Z+W) := by
  unfold diff quad secondPair
  rw [trace_mul_comm Z D,trace_mul_comm W B,trace_mul_comm (Z+W) (D+B)]
  ring

theorem spin_quad (c : Edges) (J D B T R P Q L N Z W A C : Mat d) :
    diff c D B T R (rotA J D P Z) (rotA J B Q W) (rotA J T L A) (rotA J R N C) +
    2 * quad c (rotV J D P) (rotV J B Q) (rotV J T L) (rotV J R N) =
      diff c D B T R Z W A C + 2 * quad c P Q L N := by
  rw [hess_pairs,hess_pairs]
  simp only [rotV_add,rotA_add,spin_pair]

theorem rotate_hess (c : Edges) (J : Mat (2*n+1)) (v a : Fin 4 → Mat (2*n+1)) :
    Hess n c (fun i => rotV J (sPhys n i) (v i)) (fun i => rotA J (sPhys n i) (v i) (a i)) =
      Hess n c v a := by
  simp only [Hess,rotV_add,rotA_add,rotV_sub,rotA_sub,sPhys_sum_left,sPhys_sum_right,
    sPhys_dif_left,sPhys_dif_right,spin_quad]

theorem hess_shift (c : Edges) (v a u : Fin 4 → Mat (2*n+1))
    (ha : ∀ i, anti (sPhys n i) (a i) + (v i*v i + v i*v i) = 0)
    (hu : ∀ i, anti (sPhys n i) (u i) + (v i*v i + v i*v i) = 0) :
    Hess n c v a - Hess n c v u = trace (KPhys n c * ((∑ i, a i) - ∑ i, u i)) := by
  have ht (i) : anti (sPhys n i) (a i-u i) = 0 := by
    have he : anti (sPhys n i) (a i-u i) = anti (sPhys n i) (a i) - anti (sPhys n i) (u i) := by
      unfold anti
      noncomm_ring
    rw [he,sub_eq_zero]
    exact add_right_cancel ((ha i).trans (hu i).symm)
  rw [← Finset.sum_sub_distrib,← phys_diff c _ ht]
  simp only [Hess,diff,add_mul,mul_add,sub_mul,mul_sub,trace_add,trace_sub]
  ring

theorem intrinsic (c : Edges) {v a w z : Fin 4 → Mat (2*n+1)}
    (hv : Jet n v a) (hw : Jet n w z) (hs : ∑ i, v i = ∑ i, w i)
    (hk : KPhys n c * (∑ i, w i) = (∑ i, w i) * KPhys n c) :
    Hess n c v a - trace (KPhys n c * ∑ i, a i) =
      Hess n c w z - trace (KPhys n c * ∑ i, z i) := by
  have hsym (i) : (v i-w i)ᵀ = v i-w i := by rw [transpose_sub,hv.1,hw.1]
  have ht (i) : anti (sPhys n i) (v i-w i) = 0 := by
    have he : anti (sPhys n i) (v i-w i) = anti (sPhys n i) (v i) - anti (sPhys n i) (w i) := by
      unfold anti
      noncomm_ring
    rw [he,hv.2.1,hw.2.1,sub_self]
  have hz : ∑ i, (v i-w i) = 0 := by rw [Finset.sum_sub_distrib,hs,sub_self]
  obtain ⟨J,_,he⟩ := Physical.orbit_real (Rigid.caseII n) rfl rfl rfl rfl _ hsym ht hz
  have hvec : v = fun i => rotV J (sPhys n i) (w i) := by
    funext i
    exact sub_eq_iff_eq_add.mp (he i)
  let u := fun i => rotA J (sPhys n i) (w i) (z i)
  have hu (i) : anti (sPhys n i) (u i) + (v i * v i + v i * v i) = 0 := by
    rw [hvec]
    exact (rot_square (sPhys_sq n i) (hw.2.1 i) (hw.2.2 i) J).2
  have hr : Hess n c v u = Hess n c w z := by rw [hvec]; exact rotate_hess _ _ _ _
  have hu' : ∑ i, u i = (bracket J (∑ i, w i) + bracket J (∑ i, w i)) + ∑ i, z i := by
    rw [Fin.sum_univ_four]
    simp only [u,rotA_add,← Fin.sum_univ_four,sPhys_sum]
    simp [rotA,bracket]
  have heq := hess_shift c v a u hv.2.2 hu
  have hbr : trace (KPhys n c * bracket J (∑ i, w i)) = 0 :=
    trace_bracket_vanish (Matrix.traceLinearMap _ ℝ ℝ) Matrix.trace_mul_comm _ _ _ hk
  rw [hr,hu',mul_sub,trace_sub,mul_add,mul_add,trace_add,trace_add,hbr] at heq
  linarith

end SynchronousBinary.Tsirelson.Band.Contrast
