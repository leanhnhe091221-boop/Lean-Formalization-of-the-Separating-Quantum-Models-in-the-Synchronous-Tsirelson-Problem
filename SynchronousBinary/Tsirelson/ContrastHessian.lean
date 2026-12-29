import SynchronousBinary.Tsirelson.ContrastLift

/-! Evaluation of the multiplier-adjusted Hessian in the physical basis.
The accelerated roots have the same disjoint supports as the two matchings.
Only the first root derivatives enter the final formula. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band.Contrast
open Matrix Response
open Rigid (Site leftFlip rightFlip)
set_option maxHeartbeats 1800000
variable {d n : ℕ}

theorem matching_orthogonal (U V : Mat (2*n+1))
    (hu : ∀ i j, TPhys n i j = 0 → U i j = 0)
    (hv : ∀ i j, RPhys n i j = 0 → V i j = 0) : trace (U*V) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  change (U*V) i i = 0
  rw [mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h : i = j
  · subst j
    rw [hu _ _ (TPhys_diag i),zero_mul]
  by_cases he : leftFlip i = j
  · have hf : rightFlip j ≠ i := by
      intro h'
      have ha := congrArg Fin.val he
      have hb := congrArg Fin.val h'
      simp only [leftFlip,rightFlip] at ha hb
      split_ifs at ha hb <;> omega
    rw [hv _ _ (by rw [RPhys_apply,if_neg hf]),mul_zero]
  · rw [hu _ _ (by rw [TPhys_apply,if_neg he]),zero_mul]

theorem trace_rotA (J S V A : Mat d) : trace (rotA J S V A) = trace A := by
  have h (U : Mat d) : trace (bracket J U) = 0 := by
    rw [bracket,trace_sub,trace_mul_comm,sub_self]
  simp [rotA,h]

theorem spin_square (J D P : Mat d) :
    trace (D * rotA J D P 0) + trace (rotV J D P * rotV J D P) = trace (P*P) := by
  have h := spin_pair J D D P P 0 0
  rw [secondPair,secondPair,trace_mul_comm (rotA J D P 0) D,
    mul_zero,zero_mul,trace_zero] at h
  linarith

theorem hess_eval (c : Edges) {b : ℝ} (D B T R J P Q L N A C X K : Mat d)
    (hs : D+B = b • 1) (hx : X = bracket J D + P + Q)
    (hk : K * X = X * K) (ha : trace A = 0) (hc : trace C = 0)
    (har : trace (A*R) = 0) (htc : trace (T*C) = 0) (hln : trace (L*N) = 0) :
    let Z := rotA J D P 0
    let U := rotA J T L A
    diff c D B T R Z 0 U C + 2 * quad c (rotV J D P) Q (rotV J T L) N - trace (K * Z) =
    leftEdge c * trace (P*P) + rightEdge c * trace (Q*Q) -
      trace ((K - (leftCross c • T + rightCross c • R)) * bracket J (P-Q)) +
    leftCross c * trace (X * (bracket J T + (L+L))) +
    rightCross c * trace (X * (-bracket J R + (N+N))) -
    mixedCross c * trace (bracket J T * bracket J R) -
    2*mixedCross c * trace (L * bracket J R) +
    2*mixedCross c * trace (bracket J T * N) + meanCross c * trace (X*X) := by
  have h := chain_second_derivative (Matrix.traceLinearMap (Fin d) ℝ ℝ)
    Matrix.trace_mul_comm (leftEdge c) (rightEdge c) (leftCross c)
    (rightCross c) (mixedCross c) K J D T R L N P Q X hx hk
  simp only [traceLinearMap_apply] at h
  refine Eq.trans ?_ (congrArg (· + meanCross c * trace (X*X)) h)
  have hx' : rotV J D P + Q = X := hx.symm
  have hu : trace (rotA J T L A * R) =
      trace (bracket J (bracket J T) * R) + 2 * trace (bracket J L * R) := by
    simp only [rotA,add_mul,trace_add,har]
    ring
  have hw : trace (rotV J T L * N) = trace (bracket J T * N) := by
    rw [rotV,add_mul,trace_add,hln,add_zero]
  have hz : bracket J (bracket J D) + (bracket J P + bracket J P) = rotA J D P 0 :=
    (add_zero _).symm
  have hv : L + bracket J T = rotV J T L := add_comm _ _
  have hd := spin_square J D P
  rw [diff,quad,hx',hs,hu,hw,htc,hz,hv]
  simp only [mul_zero,add_zero,trace_zero,sub_mul,add_mul,
    smul_mul_assoc,mul_smul_comm,mul_one,one_mul,trace_add,trace_sub,trace_smul,
    trace_rotA,ha,hc,smul_eq_mul]
  linear_combination leftEdge c * hd

/-- Formula (13.5) for every admissible jet, including the constant edge
coefficient and the multiplier pairing with the total acceleration. -/
theorem hess_chain (c : Edges) (X : Mat (2*n+1)) (htr : trace X = 0)
    (hsym : Xᵀ = X) (hk : KPhys n c * X = X * KPhys n c)
    {v a : Fin 4 → Mat (2*n+1)} (hv : Jet n v a) (hs : ∑ i, v i = X) :
    Hess n c v a - trace (KPhys n c * ∑ i, a i) =
      mPhys n c X + meanCross c * trace (X*X) := by
  obtain ⟨w,z,hw,hp,hq,hl,hn,hz,hw',ha,hc⟩ := lift_chain X htr hsym
  have hx := chain_decomp xPhys (xPhys_injective n) X
  have he : ∑ i, w i = X := by
    rw [Fin.sum_univ_four,add_assoc (w 0+w 1),hp,hq]
    exact hx.symm
  rw [intrinsic c hv hw (hs.trans he.symm) (by rw [he]; exact hk)]
  rw [Hess,hz,hw',ha,hc,hp,hq,hl,hn,Fin.sum_univ_four,add_assoc (z 0+z 1),hz,hw',add_zero]
  apply hess_eval c (b:=bPhys n)
  · unfold BPhys
    abel
  · exact hx
  · exact hk
  · exact (left_motion X).trA
  · exact (right_motion X htr).trA
  · apply matching_orthogonal
    · intro i j h
      simp [acceleration,h]
    · exact fun _ _ h => h
  · apply matching_orthogonal
    · exact fun _ _ h => h
    · intro i j h
      simp [acceleration,h]
  · apply matching_orthogonal
    · intro i j h
      simp [rootT,h]
    · intro i j h
      simp [rootR,h]

end SynchronousBinary.Tsirelson.Band.Contrast
