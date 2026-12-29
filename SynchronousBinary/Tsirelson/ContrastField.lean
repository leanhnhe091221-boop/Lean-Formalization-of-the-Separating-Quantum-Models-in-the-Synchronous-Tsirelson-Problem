import SynchronousBinary.Tsirelson.ContrastLagrange

/-! The same constrained Hessian in the ambient coordinates.
The diagonal part of the symmetric matrix cancels against the
differentiated symmetry constraints. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band.Contrast
open Matrix Response
set_option maxHeartbeats 2400000
variable {d n : ℕ}

def field (c : Edges) (s : Fin 4 → Mat d) (i : Fin 4) :=
  ∑ j, c i j • s j

def adjustment (c : Edges) : Fin 4 → ℝ :=
  ![c 0 1 + 2 * leftCross c - c 0 0,c 0 1 - 2 * leftCross c - c 1 1,
    c 2 3 + 2 * rightCross c - c 2 2,c 2 3 - 2 * rightCross c - c 3 3]

theorem diff_expansion (c : Edges) (h : ∀ i j, c i j = c j i)
    (s v : Fin 4 → Mat d) :
    diff c (s 0+s 1) (s 2+s 3) (s 0-s 1) (s 2-s 3)
      (v 0+v 1) (v 2+v 3) (v 0-v 1) (v 2-v 3) =
    (∑ i, trace (field c s i * v i)) + ∑ i, adjustment c i * trace (s i * v i) := by
  have he (i j) := trace_mul_comm (v i) (s j)
  simp [diff,field,adjustment,Fin.sum_univ_four,mul_add,add_mul,mul_sub,sub_mul,
    he,h 1 0,h 2 0,h 2 1,h 3 0,h 3 1,h 3 2,
    leftEdge,rightEdge,leftCross,rightCross,meanCross,mixedCross]
  ring

theorem quad_expansion (c : Edges) (h : ∀ i j, c i j = c j i)
    (v : Fin 4 → Mat d) :
    2 * quad c (v 0+v 1) (v 2+v 3) (v 0-v 1) (v 2-v 3) =
    (∑ i, ∑ j, c i j * trace (v i * v j)) + ∑ i, adjustment c i * trace (v i * v i) := by
  have he := diff_expansion c h v v
  simp only [field,Finset.sum_mul,trace_sum,smul_mul_assoc,trace_smul,smul_eq_mul] at he
  have hh : (∑ i, ∑ j, c i j * trace (v i * v j)) =
      ∑ i, ∑ j, c i j * trace (v j * v i) := by
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (c i j * ·) (trace_mul_comm _ _)
  rw [hh,← he,diff,quad]
  ring

theorem phys_field (c : Edges) (h : ∀ i j, c i j = c j i)
    (v : Fin 4 → Mat (2*n+1)) (ht : ∀ i, anti (sPhys n i) (v i) = 0) :
    ∑ i, trace (field c (sPhys n) i * v i) = trace (KPhys n c * ∑ i, v i) := by
  have he i : trace (sPhys n i * v i) = 0 := by
    have h₀ := congrArg Matrix.trace (ht i)
    rw [anti,trace_add,trace_mul_comm (v i),trace_zero] at h₀
    linarith
  have hm := diff_expansion c h (sPhys n) v
  rw [sPhys_sum_left,sPhys_sum_right,sPhys_dif_left,sPhys_dif_right,phys_diff c _ ht] at hm
  simpa only [he,mul_zero,Finset.sum_const_zero,add_zero] using hm.symm

theorem phys_commute (c : Edges) (h : ∀ i j, c i j = c j i) (n : ℕ) (i : Fin 4) :
    Commute (field c (sPhys n) i - KZero n c) (sPhys n i) := by
  let S := sPhys n i
  let F := field c (sPhys n) i - KZero n c
  have ht (J : Mat (2*n+1)) : trace (F * bracket J S) = 0 := by
    let v := fun k => if k = i then bracket J S else 0
    have ha (k) : anti (sPhys n k) (v k) = 0 := by
      by_cases e : k = i
      · subst k
        have hs : S*S = 1 := sPhys_sq _ _
        change anti S (if i = i then bracket J S else 0) = 0
        rw [if_pos rfl,anti,bracket]
        linear_combination (norm := noncomm_ring) J * hs - hs * J
      · simp [v,e,anti]
    have he := phys_field c h v ha
    have hsum : ∑ k, v k = bracket J S := by simp [v]
    have trj : trace (bracket J S) = 0 := by rw [bracket,trace_sub,trace_mul_comm,sub_self]
    rw [hsum,← KZero_pair c _ trj,Finset.sum_eq_single i] at he
    · change trace ((field c (sPhys n) i - KZero n c) * bracket J S) = 0
      rw [sub_mul,trace_sub,sub_eq_zero]
      simpa [v] using he
    · intro k _ e
      simp [v,e]
    · simp
  let Y := bracket S F
  have hs : trace (Y * Yᴴ) = 0 := by
    have he := trace_bracket (Matrix.traceLinearMap (Fin (2*n+1)) ℝ ℝ)
      Matrix.trace_mul_comm F Yᴴ S
    exact he.symm.trans (ht _)
  exact (sub_eq_zero.mp (trace_mul_conjTranspose_self_eq_zero_iff.mp hs)).symm

theorem phys_hessian (c : Edges) (h : ∀ i j, c i j = c j i)
    (X : Mat (2*n+1)) (hs : Xᵀ = X) (ht : trace X = 0)
    (hk : KZero n c * X = X * KZero n c)
    (v : Fin 4 → Mat (2*n+1)) (hv : ∀ i, (v i)ᵀ = v i)
    (ha : ∀ i, anti (sPhys n i) (v i) = 0) (hx : ∑ i, v i = X) :
    (∑ i, ∑ j, c i j * trace (v i * v j)) -
      ∑ i, trace ((field c (sPhys n) i - KZero n c) * sPhys n i * (v i * v i)) =
        mPhys n c X + meanCross c * trace (X*X) := by
  let a i := -(sPhys n i * (v i * v i))
  have he i : v i * sPhys n i = -(sPhys n i * v i) := by
    exact eq_neg_of_add_eq_zero_right (ha i)
  have hsa i : sPhys n i * a i = -(v i * v i) := by
    unfold a
    rw [mul_neg,← mul_assoc,sPhys_sq,one_mul]
  have hac i : anti (sPhys n i) (a i) + (v i*v i + v i*v i) = 0 := by
    rw [anti,hsa]
    have hc : v i * v i * sPhys n i = sPhys n i * (v i * v i) := by
      rw [mul_assoc,he,mul_neg,← mul_assoc,he,neg_mul,neg_neg,mul_assoc]
    unfold a
    rw [neg_mul,mul_assoc,hc,← mul_assoc,sPhys_sq,one_mul]
    abel
  have hta : trace (∑ i, a i) = 0 := by
    rw [trace_sum]
    apply Finset.sum_eq_zero
    intro i _
    have hmi := trace_mul_cycle (sPhys n i) (v i) (v i)
    rw [he,neg_mul,trace_neg] at hmi
    unfold a
    rw [trace_neg,← mul_assoc]
    linarith
  have hk' : KPhys n c * X = X * KPhys n c := by
    unfold KZero at hk
    rw [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one] at hk
    exact sub_left_inj.mp hk
  have hh := hess_chain c X ht hs hk' (v:=v) (a:=a) ⟨hv,ha,hac⟩ hx
  rw [← KZero_pair c _ hta,Hess,← sPhys_sum_left,← sPhys_sum_right,
    ← sPhys_dif_left,← sPhys_dif_right,diff_expansion c h,quad_expansion c h] at hh
  refine Eq.trans ?_ hh
  have hr i : trace ((field c (sPhys n) i - KZero n c) * sPhys n i * (v i * v i)) =
      -(trace (field c (sPhys n) i * a i) - trace (KZero n c * a i)) := by
    unfold a
    rw [mul_assoc,sub_mul,mul_neg,mul_neg,trace_sub,trace_neg,trace_neg]
    ring
  simp only [hr,hsa,trace_neg,Finset.sum_neg_distrib,Finset.sum_sub_distrib,mul_neg,
    Finset.mul_sum,trace_sum]
  ring

end SynchronousBinary.Tsirelson.Band.Contrast
