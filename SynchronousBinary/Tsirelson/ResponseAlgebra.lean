import SynchronousBinary.ProjectionAlgebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic

/-! Algebra in §§12–13. The trace identities apply to real algebras, including complex
matrix algebras viewed over the reals with the real part of the trace. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response

section Ring
variable {A : Type*} [Ring A]

def bracket (a b : A) := a * b - b * a

/-- Equation (12.3). No commutation of the two projections is assumed. -/
theorem corner_quadratic (R P : A) (hR : R * R = R) (hP : P * P = P) :
    let Z := P - R
    R * Z * R = -(R * (Z * Z) * R) ∧
      (1 - R) * Z * (1 - R) = (1 - R) * (Z * Z) * (1 - R) := by
  dsimp
  have hr (x : A) : R*(R*x) = R*x := by rw [←mul_assoc, hR]
  have hp (x : A) : P*(P*x) = P*x := by rw [←mul_assoc, hP]
  constructor <;> noncomm_ring [hR, hP, hr, hp]

/-- Tangent projection in the two complementary corners of R. -/
def off (R V : A) : A := R * V * (1 - R) + (1 - R) * V * R

theorem off_tangent (R V : A) (hR : R * R = R) :
    R * off R V + off R V * R = off R V := by
  unfold off
  have hr (x : A) : R*(R*x) = R*x := by rw [←mul_assoc, hR]
  noncomm_ring [hR, hr]

theorem normal_quadratic (R P : A) (hR : R * R = R) (hP : P * P = P) :
    let Z := P - R
    Z - off R Z = (1 - R) * (Z * Z) * (1 - R) - R * (Z * Z) * R := by
  obtain ⟨h₁,h₂⟩ := corner_quadratic R P hR hP
  dsimp
  rw [sub_eq_add_neg _ (R * _ * R), ← h₁, ← h₂]
  unfold off
  noncomm_ring

theorem tangent_generator (R W : A) (hR : R * R = R) (hW : R * W + W * R = W) :
    bracket (bracket W R) R = W := by
  have h : R * W * R = 0 := by
    linear_combination (norm := noncomm_ring) R * hW - hR * W
  unfold bracket
  linear_combination (norm := noncomm_ring) W * hR + hR * W - 2 * h + hW

theorem tangent_generator_skew [StarRing A] (R W : A) (hR : star R = R) (hW : star W = W) :
    star (bracket W R) = -bracket W R := by
  simp only [bracket, star_sub, star_mul, hR, hW, neg_sub]

theorem sum_second_derivative (J X D P Q : A) (hX : X = bracket J D + P + Q) :
    bracket J (bracket J D) + (bracket J P + bracket J P) =
      bracket J X + bracket J (P - Q) := by
  rw [hX]
  unfold bracket
  noncomm_ring

end Ring

section Trace
variable {A : Type*} [Ring A] [Algebra ℝ A]
    (tr : A →ₗ[ℝ] ℝ) (cyc : ∀ a b, tr (a * b) = tr (b * a))

include cyc

theorem trace_bracket (a b c : A) :
    tr (a * bracket b c) = tr (bracket c a * b) := by
  simp only [bracket, mul_sub, sub_mul, map_sub]
  rw [← mul_assoc a b c, cyc (a*b) c, ← mul_assoc a c b, mul_assoc c a b]

theorem trace_mixed (J T R : A) :
    tr (bracket J T * R) = -tr (T * bracket J R) := by
  rw [trace_bracket tr cyc T J R]
  simp only [bracket, sub_mul, map_sub]
  rw [mul_assoc J T R, cyc J (T * R), mul_assoc T J R, cyc T (J * R),
    mul_assoc J R T, cyc J (R * T)]
  ring

theorem trace_bracket_vanish (K J X : A) (h : K * X = X * K) :
    tr (K * bracket J X) = 0 := by
  rw [trace_bracket tr cyc, bracket, h, sub_self, zero_mul, map_zero]

omit cyc in
/-- The commutator identity used to recover the cross coefficient h in (13.4). -/
theorem bracket_pair (b : ℝ) (D B T R : A) (hD : D + B = b • (1 : A))
    (hT : D * T + T * D = 0) (hR : B * R + R * B = 0) :
    bracket D (T * R + R * T) = (-(2*b)) • bracket T R := by
  have hDR : D * R + R * D = (2*b) • R := by
    have h : (D+B) * R + R * (D+B) = (2*b) • R := by
      rw [hD, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, two_mul, add_smul]
    linear_combination (norm := noncomm_ring) h - hR
  unfold bracket
  rw [neg_smul, smul_sub, ← mul_smul_comm, ← smul_mul_assoc]
  linear_combination (norm := noncomm_ring) hT * R - R * hT + hDR * T - T * hDR

/-- For the two alternating matchings, the diagonal part P+Q has zero pairing
with TR+RT. The remaining part of the velocity then gives precisely (13.4). -/
theorem cross_pairing (b : ℝ) (D B T R J P Q X : A)
    (hD : D + B = b • (1 : A)) (hT : D * T + T * D = 0)
    (hR : B * R + R * B = 0) (hX : X = bracket J D + P + Q)
    (hd : tr ((T*R + R*T) * (P+Q)) = 0) :
    tr ((T*R + R*T) * X) = -(2*b) * tr (J * bracket T R) := by
  rw [hX, add_assoc, mul_add, map_add, hd, add_zero, trace_bracket tr cyc,
    bracket_pair b D B T R hD hT hR, smul_mul_assoc, map_smul, smul_eq_mul,
    cyc (bracket T R) J]

/-- The representative of the multiplier chosen in (13.4). -/
def multiplier (b lam nu p q h : ℝ) (D T R : A) : A :=
  lam • D - ((lam + nu) / (2*b)) • (D*D) + p • T + q • R -
    (h / (2*b)) • (T*R + R*T)

theorem multiplier_pairing (b lam nu p q h : ℝ) (hb : b ≠ 0)
    (D B T R J P Q X : A)
    (hD : D + B = b • (1 : A)) (hT : D * T + T * D = 0)
    (hR : B * R + R * B = 0) (hX : X = bracket J D + P + Q)
    (hd : tr ((T*R + R*T) * (P+Q)) = 0)
    (hQ : tr Q = 0) (hDP : tr (D * D * P) = 0) (hBQ : tr (B * B * Q) = 0) :
    tr (multiplier b lam nu p q h D T R * X) =
      lam * tr (D * P) + nu * tr (B * Q) + p * tr (T * X) +
        q * tr (R * X) + h * tr (J * bracket T R) := by
  have hcross := cross_pairing tr cyc b D B T R J P Q X hD hT hR hX hd
  have hDX : tr (D * X) = tr (D * P) - tr (B * Q) := by
    have hq : tr (D * Q) + tr (B * Q) = 0 := by
      rw [← map_add, ← add_mul, hD, smul_mul_assoc, one_mul, map_smul, hQ, smul_zero]
    rw [hX, mul_add, mul_add, map_add, map_add, trace_bracket_vanish tr cyc D J D rfl]
    linarith
  have hD2X : tr (D * D * X) = -(2*b) * tr (B * Q) := by
    have hz : tr (D * D * bracket J D) = 0 :=
      trace_bracket_vanish tr cyc (D * D) J D (mul_assoc _ _ _)
    rw [hX, mul_add, mul_add, map_add, map_add, hz, hDP, zero_add, zero_add]
    have he : D = b • (1:A) - B := eq_sub_of_add_eq hD
    rw [he]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      map_sub, map_smul, smul_eq_mul, hBQ, hQ]
    ring
  unfold multiplier
  simp only [sub_mul, add_mul, smul_mul_assoc, map_sub, map_add, map_smul, smul_eq_mul]
  rw [add_mul, map_add] at hcross
  rw [hDX, hD2X, hcross]
  field_simp
  ring

/-- Equality between the unsimplified second derivative (Appendix B.3) and
the chain expression (13.5), under the required commuting-velocity condition. -/
theorem chain_second_derivative (lam nu p q h : ℝ) (K J D T R T' R' P Q X : A)
    (hX : X = bracket J D + P + Q) (hK : K * X = X * K) :
    let V := p • T + q • R
    let Z := bracket J (bracket J D) + (bracket J P + bracket J P)
    lam * tr (P*P) + nu * tr (Q*Q) +
        2 * tr ((p • (T' + bracket J T) + q • R') * X) + tr ((V-K) * Z) +
        h * (tr (bracket J (bracket J T) * R) +
          2 * tr (bracket J T' * R) + 2 * tr (bracket J T * R')) =
      lam * tr (P*P) + nu * tr (Q*Q) - tr ((K-V) * bracket J (P-Q)) +
        p * tr (X * (bracket J T + (T'+T'))) +
        q * tr (X * (-bracket J R + (R'+R'))) -
        h * tr (bracket J T * bracket J R) -
        2*h * tr (T' * bracket J R) + 2*h * tr (bracket J T * R') := by
  dsimp
  have tm (U : A) : tr (U * bracket J X) = -tr (bracket J U * X) := by
    rw [trace_mixed tr cyc J U X, neg_neg]
  rw [sum_second_derivative J X D P Q hX, mul_add (p • T + q • R - K),
    map_add, sub_mul _ K (bracket J X), map_sub, trace_bracket_vanish tr cyc K J X hK,
    add_mul (p • T) (q • R) (bracket J X), map_add,
    smul_mul_assoc p T, smul_mul_assoc q R, map_smul, map_smul,
    tm T, tm R,
    trace_mixed tr cyc J (bracket J T) R, trace_mixed tr cyc J T' R]
  rw [cyc X (bracket J T + (T'+T')), cyc X (-bracket J R + (R'+R'))]
  simp only [sub_mul, add_mul, neg_mul, smul_mul_assoc, map_add, map_sub, map_neg,
    map_smul, smul_eq_mul]
  ring

end Trace
end SynchronousBinary.Tsirelson.Response
