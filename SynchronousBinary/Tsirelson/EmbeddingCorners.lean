import Mathlib.Algebra.Star.StarProjection
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-! §17. Partial isometries reconstructed from the two square tests, the
triangle relation and the unitary representation in the first corner. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace SynchronousBinary.Tsirelson.Corners
variable {B : Type*} [Ring B] [StarRing B]

/-- An arrow from the q corner to the p corner. -/
structure Arrow (p q v : B) : Prop where
  left : p * v = v
  right : v * q = v
  range : v * star v = p
  initial : star v * v = q

variable {p q r a b c : B}

theorem Arrow.adjoint (ha : Arrow p q a) : Arrow q p (star a) := by
  refine ⟨?_,?_,?_,?_⟩
  · have he : star q = q := by rw [← ha.initial,star_mul,star_star]
    simpa only [star_mul,he] using congrArg star ha.right
  · have he : star p = p := by rw [← ha.range,star_mul,star_star]
    simpa only [star_mul,he] using congrArg star ha.left
  · rw [star_star,ha.initial]
  · rw [star_star,ha.range]

theorem Arrow.comp (ha : Arrow p q a) (hb : Arrow q r b) : Arrow p r (a * b) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [← mul_assoc,ha.left]
  · rw [mul_assoc,hb.right]
  · rw [star_mul, ← mul_assoc, mul_assoc a b, hb.range, ha.right, ha.range]
  · rw [star_mul, ← mul_assoc, mul_assoc (star b), ha.initial, hb.adjoint.right, hb.initial]

/-- Subtraction of the two square relations eliminates the diagonal blocks. -/
theorem from_squares [Algebra ℝ B] (hp : IsStarProjection p) (hq : IsStarProjection q)
    (ho : p * q = 0) {T : B} (hs : star T = T)
    (hl : (p+q)*T = T) (hr : T*(p+q) = T)
    (ht : T*T = p+q) (ht' : (T + (p-q)) * (T + (p-q)) = (p+q)+(p+q)) :
    Arrow p q (p*T*q) ∧ T = p*T*q + star (p*T*q) := by
  have ho' : q*p = 0 := by
    simpa only [star_mul,hp.isSelfAdjoint.star_eq,hq.isSelfAdjoint.star_eq,star_zero]
      using congrArg star ho
  have hd : (p-q)*(p-q) = p+q := by
    simp only [sub_mul,mul_sub,hp.isIdempotentElem.eq,hq.isIdempotentElem.eq,
      ho,ho',sub_zero,zero_sub,sub_neg_eq_add]
  have hant : (p-q)*T + T*(p-q) = 0 := by
    rw [add_mul,mul_add,mul_add,ht,hd] at ht'
    rw [← add_left_cancel_iff (a := p+q+(p+q)), add_zero]
    exact (by abel : p+q+(p+q)+((p-q)*T+T*(p-q)) =
        (p+q+T*(p-q))+((p-q)*T+(p+q))).trans ht'
  have he : p*T = T*q := by
    have hx : (p*T-T*q)+(p*T-T*q) = 0 := by
      calc
        _ = ((p-q)*T + T*(p-q)) + ((p+q)*T - T*(p+q)) := by
          simp only [add_mul,mul_add,mul_sub,sub_mul]
          abel
        _ = 0 := by rw [hant,hl,hr,sub_self,add_zero]
    apply sub_eq_zero.mp
    have hc := congrArg (fun z : B => (1/2 : ℝ) • z) hx
    simp only [← two_smul ℝ, smul_smul, smul_zero] at hc
    norm_num at hc
    exact hc
  have hv : p*T*q = p*T := by rw [he,mul_assoc,hq.isIdempotentElem.eq]
  rw [hv]
  refine ⟨⟨?_,hv,?_,?_⟩,?_⟩
  · rw [← mul_assoc,hp.isIdempotentElem.eq]
  · rw [star_mul,hs,hp.isSelfAdjoint.star_eq,← mul_assoc,mul_assoc p,ht,
      mul_add,hp.isIdempotentElem.eq,ho,add_zero,hp.isIdempotentElem.eq]
  · rw [star_mul,hs,hp.isSelfAdjoint.star_eq,← mul_assoc,mul_assoc T p p,
      hp.isIdempotentElem.eq,mul_assoc,he,← mul_assoc,ht,add_mul,ho,
      hq.isIdempotentElem.eq,zero_add]
  · rw [star_mul,hs,hp.isSelfAdjoint.star_eq,he,add_comm,← mul_add,hr]

theorem Arrow.vanishLeft (ha : Arrow p q a) {x : B} (h : x*p = 0) : x*a = 0 := by
  rw [← ha.left, ← mul_assoc, h, zero_mul]

theorem Arrow.vanishRight (ha : Arrow p q a) {x : B} (h : q*x = 0) : a*x = 0 := by
  rw [← ha.right, mul_assoc, h, mul_zero]

theorem Arrow.reverseOrthogonal (ha : Arrow p q a) (h : p*q = 0) : q*p = 0 := by
  have hp : star p = p := by rw [← ha.range,star_mul,star_star]
  have hq : star q = q := by rw [← ha.initial,star_mul,star_star]
  simpa only [star_mul,hp,hq,star_zero] using congrArg star h

def triangle (a b c : B) : B := (a + star a) + (b + star b) + (c + star c)

/-- The (1,3) block of the third square test recovers multiplication. -/
theorem triangle_product (ha : Arrow p q a) (hb : Arrow q r b) (hc : Arrow p r c)
    (hpq : p*q=0) (hqr : q*r=0) (hpr : p*r=0)
    (hh : triangle a b c * triangle a b c = 1 + 1 + triangle a b c) : a*b = c := by
  have hleft : p * triangle a b c = a+c := by
    simp only [triangle,mul_add,ha.left,ha.adjoint.vanishLeft hpq,hb.vanishLeft hpq,
      hb.adjoint.vanishLeft hpr,hc.left,hc.adjoint.vanishLeft hpr,add_zero]
  have hright : triangle a b c * r = b+c := by
    simp only [triangle,add_mul,ha.vanishRight hqr,ha.adjoint.vanishRight hpr,
      hb.right,hb.adjoint.vanishRight hqr,hc.right,hc.adjoint.vanishRight hpr,add_zero,zero_add]
  have he := congrArg (fun x : B => p*x*r) hh
  change p*(triangle a b c * triangle a b c)*r=p*(1+1+triangle a b c)*r at he
  rw [← mul_assoc, hleft, mul_assoc, hright, mul_add p, hleft] at he
  have hac := hc.vanishLeft (ha.vanishRight (ha.reverseOrthogonal hpq))
  have hcb := hb.vanishLeft (hc.vanishRight (hb.reverseOrthogonal hqr))
  have hcc := hc.vanishLeft (hc.vanishRight (hc.reverseOrthogonal hpr))
  simpa only [add_mul,mul_add,hac,hcb,hcc,mul_one,hpr,ha.vanishRight hqr,hc.right,
    zero_add,add_zero] using he

variable {Γ : Type*} [Monoid Γ] (X Y Z : Γ → B)

/-- A unital representation into the p corner, with the identity and
both support equalities written in the ambient algebra. -/
theorem corner_representation (hX : ∀ u, Arrow p q (X u)) (hY : ∀ u, Arrow q r (Y u))
    (hZ : ∀ u, Arrow p r (Z u)) (hm : ∀ u v, X u * Y v = Z (u*v)) :
    ∃ U : Γ → B, U 1 = p ∧ (∀ u, Arrow p p (U u)) ∧
      (∀ u v, U (u*v) = U u * U v) ∧ (∀ u, U u = X u * star (X 1)) ∧
      (∀ u, U u = Z u * star (Z 1)) ∧ (∀ v, Y v = star (X 1) * U v * Z 1) := by
  let U (u : Γ) := Z u * star (Z 1)
  have hx (u) : U u = X u * star (X 1) := by
    have hu (w) : Z w = X w * Y 1 := by rw [hm, mul_one]
    unfold U
    rw [hu u,hu 1,star_mul,← mul_assoc,mul_assoc (X u), (hY 1).range, (hX u).right]
  have hy (v) : star (X 1) * U v = Y v * star (Z 1) := by
    have hz : Z v = X 1 * Y v := by rw [hm, one_mul]
    unfold U
    rw [hz,← mul_assoc,← mul_assoc,(hX 1).initial,(hY v).left]
  refine ⟨U,(hZ 1).range,fun u => (hZ u).comp (hZ 1).adjoint,?_,hx,fun u => rfl,?_⟩
  · intro u v
    rw [hx u,mul_assoc,hy,← mul_assoc,hm]
  · intro v
    rw [hy,mul_assoc,(hZ 1).initial,(hY v).right]

/-- Real parts of pairings determine the unnormalized trace of the corner
representation up to the factor two. -/
theorem corner_trace {d : B} (ha : Arrow p q a) (hd : Arrow p q d) (hpq : p*q=0)
    (θ : B →+ ℝ) (ht : ∀ x y, θ (x*y) = θ (y*x)) (hs : ∀ x, θ (star x) = θ x) :
    θ ((a + star a)*(d + star d)) = 2 * θ (a * star d) := by
  have had := hd.vanishLeft (ha.vanishRight (ha.reverseOrthogonal hpq))
  have hda := hd.adjoint.vanishLeft (ha.adjoint.vanishRight hpq)
  have he : θ (star a * d) = θ (a * star d) := by
    rw [ht,← hs (d * star a),star_mul,star_star]
  rw [add_mul,mul_add,mul_add,had,hda,zero_add,add_zero,map_add,he,two_mul]

end SynchronousBinary.Tsirelson.Corners
