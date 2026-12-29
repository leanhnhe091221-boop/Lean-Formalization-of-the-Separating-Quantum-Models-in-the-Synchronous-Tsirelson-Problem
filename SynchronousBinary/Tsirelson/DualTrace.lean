import SynchronousBinary.Tsirelson.Dual
import SynchronousBinary.Tsirelson.DualLaw

/-! §16.2. Application of the inverse-cycle identity and monotone coupling
to actual positive complex-linear traces. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
noncomputable section
namespace SynchronousBinary.Tsirelson.Dual
open scoped ComplexOrder CStarAlgebra
open TracialPositivePart VonNeumannOrder VonNeumannProjection

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ)

def realPair : Pair (selfAdjoint A) where
  toFun x :=
    { toFun := fun y => (τ ((x : A) * (y : A))).re
      map_add' := by
        intro y z
        change (τ ((x : A) * ((y : A) + (z : A)))).re = _
        rw [mul_add, map_add, Complex.add_re]
      map_smul' := by
        intro r y
        change (τ ((x : A) * (r • (y : A)))).re = r * _
        rw [mul_smul_comm, real_trace_smul] }
  map_add' := by
    intro x y
    ext z
    change (τ (((x : A) + (y : A)) * (z : A))).re = _
    rw [add_mul, map_add, Complex.add_re]
    rfl
  map_smul' := by
    intro r x
    ext y
    change (τ ((r • (x : A)) * (y : A))).re = r * _
    rw [smul_mul_assoc, real_trace_smul]
    rfl

omit [StarOrderedRing A] in
theorem realPair_apply (x y : selfAdjoint A) :
    realPair τ x y = (τ ((x : A) * (y : A))).re := rfl

omit [StarOrderedRing A] in
theorem realPair_symm (ht : ∀ x y, τ (x*y) = τ (y*x)) (x y : selfAdjoint A) :
    realPair τ x y = realPair τ y x := congrArg Complex.re (ht _ _)

theorem realPair_pos (x : selfAdjoint A) : 0 ≤ realPair τ x x :=
  (Complex.nonneg_iff.mp (τ.map_nonneg (IsSelfAdjoint.mul_self_nonneg x.property))).1

def trScore {R : Type*} [Mul R] (ρ : R → ℂ) (M : Coeff) (Z : Ix → R) :=
  ∑ i, ∑ j, M i j * (ρ (Z i * Z j)).re

def trCycle {R : Type*} [Mul R] (ρ : R → ℂ) (X : Ix → R) :=
  ∑ i, (ρ (X i * X (i+1))).re

def input {R : Type*} [AddCommGroup R] [StarAddMonoid R]
    (X : Ix → R) (hx : ∀ i, IsSelfAdjoint (X i)) (i : Ix) : selfAdjoint R :=
  ⟨X i, hx i⟩

def dualTuple {M : Coeff} (D : CycleData M)
    (X : Ix → A) (hx : ∀ i, IsSelfAdjoint (X i)) (i : Ix) : A :=
  (lap D.p (scale D.a (input X hx)) i).val

omit [PartialOrder A] [StarOrderedRing A] in
theorem dualTuple_zero {M : Coeff} (D : CycleData M)
    (X : Ix → A) (hx : ∀ i, IsSelfAdjoint (X i)) :
    ∑ i, dualTuple D X hx i = 0 := by
  let Y := scale D.a (input X hx)
  have h : ∑ i, lap D.p Y i = 0 := sum_divergence (flux D.p Y)
  have e := congrArg (selfAdjoint A).subtype h
  rw [map_sum, map_zero] at e
  exact e

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (N : VonNeumannAlgebra H) (θ : N.toStarSubalgebra →ₚ[ℂ] ℂ)

/-- A source of finitely many spectral levels produces a zero-sum tuple.
For any diffuse competitor with those new laws there is a competitor
for the original cycle. The factor two is from counting each edge once. -/
theorem diffuse_comparison (hτ : τ 1 = 1) (ht : ∀ x y, τ (x*y) = τ (y*x))
    (hθ : θ 1 = 1) (ht' : ∀ x y, θ (x*y) = θ (y*x))
    (hn : NormalOnProjections N θ) (hd : Diffuse N)
    {M : Coeff} (D : CycleData M)
    (X : Ix → A) (hx : ∀ i, IsSelfAdjoint (X i)) (hs : ∀ i, FiniteSteps (X i))
    (Z' : Ix → N.toStarSubalgebra) (hz' : ∀ i, IsSelfAdjoint (Z' i))
    (h0 : ∑ i, Z' i = 0)
    (hm : ∀ i (k : ℕ), (θ ((Z' i)^k)).re = (τ ((dualTuple D X hx i)^k)).re) :
    ∃ Y : Ix → N.toStarSubalgebra, (∀ i, IsSelfAdjoint (Y i)) ∧
      (∀ i (k : ℕ), (θ ((Y i)^k)).re = (τ ((X i)^k)).re) ∧
      2 * (trCycle θ Y - trCycle τ X) ≤ trScore θ M Z' - trScore τ M (dualTuple D X hx) := by
  let Z := dualTuple D X hx
  let V := input X hx
  have hZ (i : Ix) : IsSelfAdjoint (Z i) := (lap D.p (scale D.a V) i).property
  choose Y hy he hp using fun i => monotone_coupling τ N θ hτ ht hθ hn hd (Z i) (X i)
    (Z' i) (hZ i) (hz' i) (fun k => (hm i k).symm) (hs i)
  let W := input Y hy
  let U := input Z' hz'
  refine ⟨Y, hy, fun i k => (he i k).symm, ?_⟩
  have hu : ∑ i, U i = 0 := by
    apply (selfAdjoint _).subtype_injective
    rw [map_sum, map_zero]
    exact h0
  have h1 (i : Ix) : realPair θ (W i) (W i) = realPair τ (V i) (V i) := by
    change (θ (Y i * Y i)).re = (τ (X i * X i)).re
    simpa only [pow_two] using (he i 2).symm
  have h2 (i : Ix) : realPair θ (U i) (U i) =
      realPair τ (lap D.p (scale D.a V) i) (lap D.p (scale D.a V) i) := by
    change (θ (Z' i * Z' i)).re = (τ (dualTuple D X hx i * dualTuple D X hx i)).re
    simpa only [pow_two] using hm i 2
  apply dual_difference (realPair τ) (realPair θ) D (realPair_symm τ ht)
    (realPair_symm θ ht') (realPair_pos θ) V W U h1 h2 hu
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [scale, map_smul, smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (D.ha i).le
  change (τ (Z i * X i)).re ≤ (θ (Z' i * Y i)).re
  rw [ht, ht']
  exact hp i

end SynchronousBinary.Tsirelson.Dual
