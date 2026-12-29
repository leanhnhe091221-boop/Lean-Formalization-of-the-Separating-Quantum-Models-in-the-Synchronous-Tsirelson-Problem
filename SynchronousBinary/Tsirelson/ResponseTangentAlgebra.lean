import SynchronousBinary.Tsirelson.ResponseCritical

/-! Polarization of the Lagrange multiplier term on the tangent space.
No operator norm control on the second derivative enters the identity. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Phys
open Matrix Band
open scoped Matrix.Norms.Frobenius
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
variable {d : ℕ}

def adjust (S A W B : Mat d) := B - (1/2:ℝ) • (A*S*W + W*A*S)

theorem adjust_symm {S A W B : Mat d} (hs : Sᵀ = S) (ha : Aᵀ = A)
    (hw : Wᵀ = W) (hb : Bᵀ = B) (hc : Commute A S) :
    (adjust S A W B)ᵀ = adjust S A W B := by
  simp only [adjust,transpose_sub,transpose_smul,transpose_add,transpose_mul,hs,ha,hw,hb]
  rw [←hc.eq,mul_assoc W A,←mul_assoc S A,←hc.eq,add_comm]

theorem adjust_bracket {S A W B : Mat d} (hs : S*S = 1)
    (hw : S*W+W*S = 0) (hc : Commute A S) :
    bracket (adjust S A W B) S = bracket B S + bracket A W := by
  have h₁ : A*S*W*S = -(A*W) := by
    rw [mul_assoc _ W,eq_neg_of_add_eq_zero_right hw,mul_neg,←mul_assoc,
      mul_assoc A S S,hs,mul_one]
  have h₂ : W*A*S*S = W*A := by rw [mul_assoc _ S S,hs,mul_one]
  have h₃ : S*(A*S*W) = A*W := by
    rw [←mul_assoc,←mul_assoc,←hc.eq,mul_assoc A S S,hs,mul_one]
  have h₄ : S*(W*A*S) = -(W*A) := by
    rw [←mul_assoc,←mul_assoc,eq_neg_of_add_eq_zero_left hw,neg_mul,neg_mul,
      mul_assoc W S A,←hc.eq,←mul_assoc W A,h₂]
  rw [adjust,bracket,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,h₁,h₂,h₃,h₄]
  unfold bracket
  module

theorem adjust_trace {S A W B U T : Mat d} (hs : S*S = 1) (hc : Commute A S)
    (hu : S*U+U*S+(W*T+T*W) = 0) :
    trace (adjust S A W B*T) = trace (B*T+A*U) := by
  have e := congrArg (fun Z => trace (A*S*Z)) hu
  have h₁ : A*S*(S*U) = A*U := by
    rw [←mul_assoc,mul_assoc A S S,hs,mul_one]
  have h₂ : trace (A*S*(U*S)) = trace (A*U) := by
    rw [←mul_assoc,trace_mul_cycle,←mul_assoc,←hc.eq,mul_assoc A S S,hs,mul_one]
  have h₃ : trace (A*S*(T*W)) = trace (W*A*S*T) := by
    rw [←mul_assoc,trace_mul_cycle,←mul_assoc]
  simp only [mul_add,h₁,mul_zero,trace_add,h₂,h₃,trace_zero] at e
  rw [←mul_assoc _ W T] at e
  rw [adjust,sub_mul,smul_mul_assoc,add_mul,trace_sub,trace_smul,smul_eq_mul,trace_add,trace_add]
  linarith

theorem field_balanced (c : Edges) (hc : ∀ i j, c i j = c j i)
    (W S : Fin 4 → Mat d) :
    ∑ i, (bracket (field c W i) (S i) + bracket (field c S i) (W i)) = 0 := by
  have h (f k : Fin 4 → Mat d) :
      ∑ i, bracket (field c f i) (k i) = ∑ i, ∑ j, c i j • bracket (f j) (k i) := by
    simp only [bracket,field,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
      smul_sub,Finset.sum_sub_distrib]
  rw [Finset.sum_add_distrib,h,h]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hc i j,bracket_flip (W j),smul_neg,neg_add_cancel]

theorem sum_bracket (A : Mat d) (S : Fin 4 → Mat d) :
    ∑ i, bracket A (S i) = bracket A (∑ i, S i) := by
  simp only [bracket,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]

def second (c : Edges) (x v g : V d) (S W : Fin 4 → Mat d) (i : Fin 4) :=
  adjust (S i) (x.val + field c S i) (W i) (v.val + field c W i - g.val)

theorem second_orbit (c : Edges) (hc : ∀ i j, c i j = c j i)
    (x v g : V d) (S W : Fin 4 → Mat d) (b : ℝ) (hs : ∀ i, S i*S i = 1)
    (ht : ∀ i, S i * W i + W i * S i = 0)
    (hS : ∑ i, S i = b • 1 + x.val) (hW : ∑ i, W i = v.val)
    (hg : Commute g.val x.val) (ha : ∀ i, Commute (x.val + field c S i) (S i)) (K : Mat d) :
    ∑ i, trace (second c x v g S W i * bracket K (S i)) = 0 := by
  have e (i) : bracket (second c x v g S W i) (S i) =
      (bracket v.val (S i) - bracket g.val (S i)) + bracket x.val (W i) +
       (bracket (field c W i) (S i) + bracket (field c S i) (W i)) := by
    rw [second,adjust_bracket (hs i) (ht i) (ha i)]
    unfold bracket
    noncomm_ring
  have aux (A : Mat d) : bracket A (b • 1 + x.val) = bracket A x.val := by
    rw [bracket,bracket,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
    abel
  have h : ∑ i, bracket (second c x v g S W i) (S i) = 0 := by
    simp_rw [e]
    rw [Finset.sum_add_distrib,field_balanced c hc,add_zero,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,sum_bracket,sum_bracket,sum_bracket,hS,hW,aux,aux]
    unfold bracket
    rw [hg.eq]
    abel
  have tr (a b e : Mat d) : trace (a * bracket b e) = -trace (bracket a e * b) := by
    have ha' : trace (a * bracket b e) = trace (bracket e a * b) :=
      trace_bracket (traceLinearMap (Fin d) ℝ ℝ) trace_mul_comm a b e
    rw [ha',bracket_flip e a,neg_mul,trace_neg]
  simp_rw [tr]
  rw [Finset.sum_neg_distrib,←trace_sum,←Finset.sum_mul,h,zero_mul,trace_zero,neg_zero]

end SynchronousBinary.Tsirelson.Response.Phys
