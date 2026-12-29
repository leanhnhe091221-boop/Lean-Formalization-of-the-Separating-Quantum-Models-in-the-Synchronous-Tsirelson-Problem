import SynchronousBinary.Tsirelson.ContrastPhysical

/-! The physical score of (13.1) in sum/difference coordinates. First
variation is evaluated on arbitrary tangent vectors, independently of
any choice of lifting of the velocity sum. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band
open Matrix Response
set_option maxHeartbeats 1800000
variable {d n : ℕ}

def KPhys (n : ℕ) (c : Edges) :=
  multiplier (bPhys n) (leftEdge c) (rightEdge c) (leftCross c) (rightCross c) (mixedCross c)
    (DPhys n) (TPhys n) (RPhys n)

def mPhys (n : ℕ) (c : Edges) (X : Mat (2*n+1)) :=
  chainHessian (bPhys n) (leftEdge c) (rightEdge c) (leftCross c) (rightCross c) (mixedCross c)
    (DPhys n) (TPhys n) (RPhys n) X

def symScore (c : Edges) (s : Fin 4 → Mat d) : ℝ :=
  c 0 1 * trace (s 0 * s 1) + c 0 2 * trace (s 0 * s 2) +
  c 0 3 * trace (s 0 * s 3) + c 1 2 * trace (s 1 * s 2) +
  c 1 3 * trace (s 1 * s 3) + c 2 3 * trace (s 2 * s 3)

namespace Contrast

def quad (c : Edges) (D B T R : Mat d) : ℝ :=
  leftEdge c / 2 * trace (D*D) + rightEdge c / 2 * trace (B*B) +
  leftCross c * trace (T*(D+B)) + rightCross c * trace (R*(D+B)) +
  mixedCross c * trace (T*R) + meanCross c / 2 * trace ((D+B)*(D+B))

def diff (c : Edges) (D B T R P Q L N : Mat d) : ℝ :=
  leftEdge c * trace (D*P) + rightEdge c * trace (B*Q) +
  leftCross c * (trace (T*(P+Q)) + trace (L*(D+B))) +
  rightCross c * (trace (R*(P+Q)) + trace (N*(D+B))) +
  mixedCross c * (trace (L*R) + trace (T*N)) + meanCross c * trace ((D+B)*(P+Q))

theorem symScore_eq (c : Edges) (s : Fin 4 → Mat d) (hs : ∀ i, s i * s i = 1) :
    symScore c s = quad c (s 0+s 1) (s 2+s 3) (s 0-s 1) (s 2-s 3) -
      (c 0 1 + c 2 3) * trace (1 : Mat d) := by
  simp only [symScore,quad,mul_add,add_mul,mul_sub,sub_mul,trace_add,trace_sub,hs,
    trace_mul_comm (s 1) (s 0),
    trace_mul_comm (s 2) (s 0),
    trace_mul_comm (s 2) (s 1),
    trace_mul_comm (s 3) (s 0),
    trace_mul_comm (s 3) (s 1),
    trace_mul_comm (s 3) (s 2),leftEdge,rightEdge,meanCross,leftCross,rightCross,mixedCross]
  ring

def anti (U V : Mat d) : Mat d := U*V + V*U

theorem anti_comm (U V : Mat d) : anti U V = anti V U := add_comm _ _

theorem trace_anti (U V W : Mat d) :
    trace (anti U V * W) = trace (V * anti U W) := by
  simp only [anti,add_mul,mul_add,trace_add]
  rw [trace_mul_cycle U V W,trace_mul_cycle W U V,← mul_assoc,← mul_assoc,add_comm]

theorem trace_tangent {S V : Mat d} (hs : S*S = 1) (hv : anti S V = 0) :
    trace V = 0 := by
  have h := trace_anti S V S
  rw [hv] at h
  simp only [zero_mul,trace_zero,anti,hs,mul_add,mul_one,trace_add] at h
  linarith

theorem trace_cubic {S U V : Mat d} (hs : S*S = 1) (hu : U*U = 1) (hv : anti S V = 0) :
    trace ((S+U)*(S+U)*V) = 0 := by
  have h := trace_anti S V U
  rw [hv,zero_mul,trace_zero,trace_mul_comm,anti,add_mul,trace_add] at h
  simp only [add_mul,mul_add,hs,hu,one_mul,trace_add,trace_tangent hs hv]
  linarith

theorem trace_pair {S U V W : Mat d} (hs : S*S = 1) (hu : U*U = 1)
    (hv : anti S V = 0) (hw : anti U W = 0) :
    trace ((S+U)*(S+U)*(V+W)) = 0 := by
  rw [mul_add,trace_add,trace_cubic hs hu hv,add_comm S U,trace_cubic hu hs hw,zero_add]

theorem anti_pair {S U : Mat d} (hs : S*S = 1) (hu : U*U = 1) :
    anti (S+U) (S-U) = 0 := by
  unfold anti
  noncomm_ring [hs,hu]

theorem anti_tangent {S U V W : Mat d} (hv : anti S V = 0) (hw : anti U W = 0) :
    anti (S+U) (V-W) + anti (S-U) (V+W) = 0 := by
  unfold anti at *
  linear_combination (norm := noncomm_ring) 2 * hv - 2 * hw

theorem cross_tangent {b : ℝ} {D B T R P L : Mat d} (hs : D+B = b • 1)
    (hr : anti B R = 0) (ht : anti D L + anti T P = 0) :
    trace ((T*R + R*T)*P) = -(2*b) * trace (L*R) := by
  have he : anti D R = (2*b) • R := by
    have ha : anti D R + anti B R = anti (D+B) R := by
      unfold anti
      noncomm_ring
    rw [hr,add_zero,hs,anti,anti,smul_mul_assoc,mul_smul_comm,one_mul,mul_one] at ha
    rw [two_mul,add_smul]
    exact ha
  have h := congrArg (fun Z => trace (Z * R)) ht
  simp only [add_mul,trace_add,zero_mul,trace_zero,trace_anti D,trace_anti T,he,
    mul_smul_comm,trace_smul,smul_eq_mul] at h
  rw [trace_mul_comm _ P]
  unfold anti at h
  linarith

theorem multiplier_diff (c : Edges) {b : ℝ} (hb : b ≠ 0) (D B T R P Q L N : Mat d)
    (hs : D+B = b • 1) (ht : anti D T = 0) (hr : anti B R = 0)
    (hl : anti D L + anti T P = 0) (hn : anti B N + anti R Q = 0)
    (hp : trace P = 0) (hq : trace Q = 0) (hlt : trace L = 0) (hnt : trace N = 0)
    (hdp : trace (D*D*P) = 0) (hbq : trace (B*B*Q) = 0) :
    diff c D B T R P Q L N =
      trace (multiplier b (leftEdge c) (rightEdge c) (leftCross c)
        (rightCross c) (mixedCross c) D T R * (P+Q)) := by
  have he : trace (D*Q) = -trace (B*Q) := by
    have hh := congrArg (fun A => trace (A * Q)) hs
    simp only [add_mul,trace_add,smul_mul_assoc,one_mul,trace_smul,hq,smul_zero] at hh
    linarith
  have hh : trace (D*D*Q) = -(2*b) * trace (B*Q) := by
    rw [show D = b • (1:Mat d) - B from eq_sub_of_add_eq hs]
    simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,
      trace_smul,smul_eq_mul,trace_sub,hbq,hq]
    ring
  have hcr := cross_tangent hs hr hl
  have hct := cross_tangent ((add_comm B D).trans hs) ht hn
  rw [add_comm (R*T),trace_mul_comm N T] at hct
  rw [diff,multiplier]
  simp only [sub_mul,add_mul,smul_mul_assoc,trace_smul,trace_add,trace_sub,smul_eq_mul,
    hs,mul_smul_comm,one_mul,mul_one,hlt,hnt,hp,hq]
  simp only [add_mul,trace_add] at hcr hct
  simp only [mul_add,trace_add,he,hh,hdp]
  field_simp
  linear_combination (mixedCross c) * (hcr+hct)

theorem phys_diff (c : Edges) (v : Fin 4 → Mat (2*n+1))
    (ht : ∀ i, anti (sPhys n i) (v i) = 0) :
    diff c (DPhys n) (BPhys n) (TPhys n) (RPhys n)
      (v 0+v 1) (v 2+v 3) (v 0-v 1) (v 2-v 3) =
      trace (KPhys n c * (∑ i, v i)) := by
  have hs (i) := sPhys_sq n i
  have h (i) := trace_tangent (hs i) (ht i)
  rw [Fin.sum_univ_four,add_assoc (v 0+v 1)]
  unfold KPhys
  apply multiplier_diff c (bPhys_pos n).ne'
  · unfold BPhys
    abel
  · rw [← sPhys_sum_left,← sPhys_dif_left]
    exact anti_pair (hs _) (hs _)
  · rw [← sPhys_sum_right,← sPhys_dif_right]
    exact anti_pair (hs _) (hs _)
  · rw [← sPhys_sum_left,← sPhys_dif_left]
    exact anti_tangent (ht _) (ht _)
  · rw [← sPhys_sum_right,← sPhys_dif_right]
    exact anti_tangent (ht _) (ht _)
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h]
  · rw [← sPhys_sum_left]
    exact trace_pair (hs _) (hs _) (ht _) (ht _)
  · rw [← sPhys_sum_right]
    exact trace_pair (hs _) (hs _) (ht _) (ht _)

def Jet (n : ℕ) (v a : Fin 4 → Mat (2*n+1)) : Prop :=
  (∀ i, (v i)ᵀ = v i) ∧ (∀ i, anti (sPhys n i) (v i) = 0) ∧
    ∀ i, anti (sPhys n i) (a i) + (v i * v i + v i * v i) = 0

def Hess (n : ℕ) (c : Edges) (v a : Fin 4 → Mat (2*n+1)) : ℝ :=
  diff c (DPhys n) (BPhys n) (TPhys n) (RPhys n)
    (a 0+a 1) (a 2+a 3) (a 0-a 1) (a 2-a 3) +
    2 * quad c (v 0+v 1) (v 2+v 3) (v 0-v 1) (v 2-v 3)

end Contrast
end SynchronousBinary.Tsirelson.Band
