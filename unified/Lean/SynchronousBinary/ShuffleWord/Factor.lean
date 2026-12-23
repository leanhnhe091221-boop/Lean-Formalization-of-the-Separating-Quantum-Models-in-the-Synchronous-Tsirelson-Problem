import SynchronousBinary.Matrix.Spectral.MatrixMomentConvexity
import SynchronousBinary.Shared.Traces.TracialWordInput
import Mathlib.Analysis.Convex.KreinMilman
import SynchronousBinary.Six.Pencils.SixPencilObstruction
import SynchronousBinary.Definitions.Factor
import SynchronousBinary.Shared.Traces.FactorCorners
import SynchronousBinary.Shared.Traces.DiffuseSmallProjections
import SynchronousBinary.Shared.Projections.ProjectionPairEndpoints

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section

/-! Passing a finite obstruction to an extreme tracial state.

Use the topology of pointwise convergence on the whole C⋆-algebra. The set
of functions giving matrix-approximable moments of the fixed tuple is closed
and convex. If it contained every extreme trace, Krein–Milman would put the
original trace there as well. The new trace need not be faithful or normal.
-/
namespace SynchronousBinary.Six
open scoped ComplexOrder
variable {A I : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

namespace ExtremeTrace

private def states (A : Type*) [CStarAlgebra A] [PartialOrder A] : Set (A → ℂ) :=
  {f | f 1 = 1 ∧ (∀ x y, f (x*y) = f (y*x)) ∧
    (∀ x y, f (x+y) = f x + f y) ∧ (∀ (c : ℂ) x, f (c • x) = c • f x) ∧
    (∀ x, 0 ≤ x → 0 ≤ f x)}

omit [StarOrderedRing A] in
private lemma mem_states (τ : A →ₚ[ℂ] ℂ) (unit : τ 1 = 1)
    (cyc : ∀ x y, τ (x*y) = τ (y*x)) : (τ : A → ℂ) ∈ states A :=
  ⟨unit, cyc, map_add τ, map_smul τ, fun _ hx => τ.map_nonneg hx⟩

private def state {f : A → ℂ} (hf : f ∈ states A) : A →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun := f
      map_add' := hf.2.2.1
      map_smul' := hf.2.2.2.1 }
    hf.2.2.2.2

private lemma compact_states : IsCompact (states A) := by
  apply (isCompact_pi_infinite (fun a : A => isCompact_closedBall (0 : ℂ) ‖a‖)).of_isClosed_subset
  · simp only [states, Set.ofPred_and, Set.ofPred_forall]
    apply IsClosed.inter (isClosed_eq (continuous_apply 1) continuous_const)
    apply IsClosed.inter (isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_apply (x*y)) (continuous_apply (y*x)))
    apply IsClosed.inter (isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_apply (x+y)) ((continuous_apply x).add (continuous_apply y)))
    apply IsClosed.inter (isClosed_iInter fun c => isClosed_iInter fun x =>
      isClosed_eq (continuous_apply (c • x)) ((continuous_apply x).const_smul c))
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_apply x)
  · intro f hf x
    have bound : ‖f x‖ ≤ ‖x‖ := TracialWords.normalized_positive_map_norm_le (state hf) hf.1 x
    simpa using bound

omit [StarOrderedRing A] in
private lemma convex_states : Convex ℝ (states A) := by
  intro f hf g hg a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, hf.1, hg.1, ← add_smul, hab, one_smul]
  · intro x y
    simp only [Pi.add_apply, Pi.smul_apply, hf.2.1 x y, hg.2.1 x y]
  · intro x y
    simp only [Pi.add_apply, Pi.smul_apply, hf.2.2.1, hg.2.2.1, smul_add]
    abel
  · intro c x
    simp only [Pi.add_apply, Pi.smul_apply, hf.2.2.2.1, hg.2.2.2.1,
      Complex.real_smul, smul_eq_mul]
    ring
  · intro x hx
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    exact add_nonneg
      (mul_nonneg (Complex.nonneg_iff.mpr ⟨ha, rfl⟩) (hf.2.2.2.2 x hx))
      (mul_nonneg (Complex.nonneg_iff.mpr ⟨hb, rfl⟩) (hg.2.2.2.2 x hx))

private lemma extreme_outside {T : Set (A → ℂ)} (closed : IsClosed T) (conv : Convex ℝ T)
    {f : A → ℂ} (hf : f ∈ states A) (out : f ∉ T) :
    ∃ g ∈ (states A).extremePoints ℝ, g ∉ T := by
  by_contra! h
  have sub : (states A).extremePoints ℝ ⊆ T := fun _ hg => h _ hg
  apply out
  apply closure_minimal (convexHull_min sub conv) closed
  rwa [closure_convexHull_extremePoints compact_states convex_states]

end ExtremeTrace
open ExtremeTrace

/-- A fixed tuple witnessing failure of matrix approximation for one tracial
state witnesses failure for some extreme tracial state on the same algebra.
Extremality is expressed using arbitrary midpoint decompositions. -/
theorem exists_extreme_nonapproximable [Fintype I] (P : I → A) (σ : A →ₚ[ℂ] ℂ)
    (unit : σ 1 = 1) (cyc : ∀ x y, σ (x*y) = σ (y*x))
    (bad : ¬MatrixApproximable (fun i j => (σ (P i*P j)).re)) :
    ∃ ρ : A →ₚ[ℂ] ℂ, ρ 1 = 1 ∧ (∀ x y, ρ (x*y) = ρ (y*x)) ∧
      ¬MatrixApproximable (fun i j => (ρ (P i*P j)).re) ∧
      ∀ (τ ν : A →ₚ[ℂ] ℂ), τ 1 = 1 → (∀ x y, τ (x*y) = τ (y*x)) →
        ν 1 = 1 → (∀ x y, ν (x*y) = ν (y*x)) →
        (∀ a, ρ a = (τ a + ν a) / 2) → ∀ a, τ a = ρ a := by
  let moments : (A → ℂ) →ₗ[ℝ] Moments I :=
    { toFun := fun f i j => (f (P i*P j)).re
      map_add' := by intros; rfl
      map_smul' := by
        intro c f
        funext i j
        simp only [Pi.smul_apply, Complex.real_smul, Complex.re_ofReal_mul,
          RingHom.id_apply, smul_eq_mul] }
  have cont : Continuous moments := continuous_pi fun i => continuous_pi fun j =>
    Complex.continuous_re.comp (continuous_apply (P i*P j))
  obtain ⟨f, hf, hbad⟩ := extreme_outside
    (matrixApproximable_isClosed.preimage cont)
    (matrixApproximable_convex.linear_preimage moments) (mem_states σ unit cyc) bad
  refine ⟨state hf.1, hf.1.1, hf.1.2.1, hbad, ?_⟩
  intro τ ν ht ct hn cn mid x
  have h : f ∈ openSegment ℝ (τ : A → ℂ) (ν : A → ℂ) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext a
    have ha : f a = (τ a + ν a) / 2 := mid a
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, ha]
    push_cast
    ring
  exact congrFun (hf.2 (mem_states τ ht ct) (mem_states ν hn cn) h) x

end SynchronousBinary.Six

/-! An extreme tracial state generates a finite factor. In the GNS model a
central selfadjoint element of trace zero would perturb the state in both
directions. Extremality and cyclicity of the vacuum force it to vanish. -/
namespace SynchronousBinary.Six
open TracialGNS
open scoped ComplexOrder
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

section
variable {B : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

private def weighted (τ : B →ₚ[ℂ] ℂ) (φ : A →⋆ₐ[ℂ] B)
    (d : B) (hd : 0 ≤ d) (hc : ∀ b, Commute d b) : A →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ (τ.toLinearMap.comp
    ((LinearMap.mulLeft ℂ d).comp φ.toAlgHom.toLinearMap))
    (fun a ha => τ.map_nonneg (Commute.mul_nonneg hd (map_nonneg φ ha) (hc (φ a))))

private lemma weighted_cyclic (τ : B →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x*y) = τ (y*x))
    (φ : A →⋆ₐ[ℂ] B) (d : B) (hd : 0 ≤ d) (hc : ∀ b, Commute d b) (x y : A) :
    weighted τ φ d hd hc (x*y) = weighted τ φ d hd hc (y*x) := by
  change τ (d*φ (x*y)) = τ (d*φ (y*x))
  rw [map_mul φ, map_mul φ, ← mul_assoc, htr, ← mul_assoc, ← (hc (φ y)).eq, mul_assoc]

private lemma trace_vanish (σ : A →ₚ[ℂ] ℂ)
    (hext : ∀ (ρ ν : A →ₚ[ℂ] ℂ), ρ 1 = 1 → (∀ x y, ρ (x*y) = ρ (y*x)) →
      ν 1 = 1 → (∀ x y, ν (x*y) = ν (y*x)) →
      (∀ a, σ a = (ρ a + ν a) / 2) → ∀ a, ρ a = σ a)
    (τ : B →ₚ[ℂ] ℂ) (one : τ 1 = 1) (htr : ∀ x y, τ (x*y) = τ (y*x))
    (φ : A →⋆ₐ[ℂ] B) (pres : ∀ a, τ (φ a) = σ a)
    (z : B) (hz : IsSelfAdjoint z) (hc : ∀ b, Commute z b)
    (mass : τ z = 0) (unit : ‖z‖ = 1) (a : A) : τ (z * φ a) = 0 := by
  have lo : 0 ≤ 1-z := sub_nonneg.mpr (by simpa only [unit,map_one] using hz.le_algebraMap_norm_self)
  have hi : 0 ≤ 1+z := by
    simpa only [sub_neg_eq_add] using sub_nonneg.mpr
      (show -z ≤ 1 by simpa only [norm_neg,unit,map_one] using hz.neg.le_algebraMap_norm_self)
  have cp (b : B) := (Commute.one_left b).add_left (hc b)
  have cm (b : B) := (Commute.one_left b).sub_left (hc b)
  let ρ := weighted τ φ (1+z) hi cp
  let ν := weighted τ φ (1-z) lo cm
  have p (x : A) : ρ x = σ x + τ (z*φ x) := by
    change τ ((1+z)*φ x) = _
    rw [add_mul,one_mul,map_add,pres]
  have m (x : A) : ν x = σ x - τ (z*φ x) := by
    change τ ((1-z)*φ x) = _
    rw [sub_mul,one_mul,map_sub,pres]
  have s1 : σ 1 = 1 := by rw [←pres,map_one,one]
  have h := hext ρ ν (by rw [p,map_one φ,mul_one,mass,add_zero,s1])
    (weighted_cyclic τ htr φ _ hi cp) (by rw [m,map_one φ,mul_one,mass,sub_zero,s1])
    (weighted_cyclic τ htr φ _ lo cm) (fun x => by rw [p,m]; ring) a
  rw [p] at h
  exact add_left_cancel (h.trans (add_zero _).symm)

private lemma center_scalar (σ : A →ₚ[ℂ] ℂ)
    (hext : ∀ (ρ ν : A →ₚ[ℂ] ℂ), ρ 1 = 1 → (∀ x y, ρ (x*y) = ρ (y*x)) →
      ν 1 = 1 → (∀ x y, ν (x*y) = ν (y*x)) →
      (∀ a, σ a = (ρ a + ν a) / 2) → ∀ a, ρ a = σ a)
    (τ : B →ₚ[ℂ] ℂ) (one : τ 1 = 1) (htr : ∀ x y, τ (x*y) = τ (y*x))
    (φ : A →⋆ₐ[ℂ] B) (pres : ∀ a, τ (φ a) = σ a)
    (sep : ∀ z : B, (∀ a : A, τ (z * φ a) = 0) → z = 0)
    (z : B) (hc : ∀ b, Commute z b) : z = τ z • (1:B) := by
  have sa (d : B) (hd : IsSelfAdjoint d) (comm : ∀ b, Commute d b) (mass : τ d = 0) :
      d = 0 := by
    by_contra h
    have nz : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr h
    have pos : 0 ≤ ‖d‖⁻¹ := by positivity
    have un : ‖‖d‖⁻¹ • d‖ = 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg pos,inv_mul_cancel₀ nz]
    have zero : τ (‖d‖⁻¹ • d) = 0 := by
      rw [← Complex.coe_smul,map_smul,mass,smul_zero]
    have k := sep _ (trace_vanish σ hext τ one htr φ pres (‖d‖⁻¹ • d)
      ((IsSelfAdjoint.all _).smul hd) (fun b => (comm b).smul_left _) zero un)
    exact (smul_ne_zero (inv_ne_zero nz) h) k
  have sym (d : B) (comm : ∀ b, Commute d b) (mass : τ d = 0) : d + star d = 0 :=
    sa _ (IsSelfAdjoint.add_star_self _) (fun b =>
      (comm b).add_left (Commute.star_left (comm (star b))))
      (by rw [map_add,map_star,mass,star_zero,add_zero])
  let d := z - τ z • (1:B)
  have comm (b : B) : Commute d b := (hc b).sub_left ((Commute.one_left b).smul_left _)
  have mass : τ d = 0 := by dsimp only [d]; rw [map_sub,map_smul,one,smul_eq_mul,mul_one,sub_self]
  have p := sym d comm mass
  have m := sym (Complex.I • d) (fun b => (comm b).smul_left _) (by rw [map_smul,mass,smul_zero])
  rw [star_smul,Complex.star_def,Complex.conj_I,neg_smul,← sub_eq_add_neg,← smul_sub] at m
  have e := sub_eq_zero.mp ((smul_eq_zero.mp m).resolve_left Complex.I_ne_zero)
  rw [← e,← two_smul ℂ d] at p
  exact sub_eq_zero.mp ((smul_eq_zero.mp p).resolve_left (by norm_num : (2:ℂ) ≠ 0))
end

private lemma gns_pairing_separates (σ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, σ (x*y) = σ (y*x))
    (z : (vonNeumannAlgebra σ htr).toStarSubalgebra)
    (h : ∀ a, vonNeumannTrace σ htr (z * intoVonNeumann σ htr a) = 0) : z = 0 := by
  let T : σ.GNS →L[ℂ] σ.GNS := z
  have orth (v : σ.GNS) : inner ℂ (vacuum σ) (T v) = 0 := by
    induction v using UniformSpace.Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih p =>
      have t := h (σ.ofPreGNS p)
      change inner ℂ (vacuum σ) (T (σ.gnsStarAlgHom (σ.ofPreGNS p) (vacuum σ))) = 0 at t
      simpa only [left_vacuum,PositiveLinearMap.toPreGNS_ofPreGNS] using t
  apply vonNeumannTrace_faithful σ htr
  rw [vonNeumannTrace_cyclic]
  exact orth ((star T) (vacuum σ))

/-- The GNS representation of an extreme tracial state has scalar center.
Extremality is formulated using midpoints of normalized positive traces. -/
theorem factor_of_extreme_trace (σ : A →ₚ[ℂ] ℂ) (h1 : σ 1 = 1)
    (htr : ∀ x y, σ (x*y) = σ (y*x))
    (hext : ∀ (ρ ν : A →ₚ[ℂ] ℂ), ρ 1 = 1 → (∀ x y, ρ (x*y) = ρ (y*x)) →
      ν 1 = 1 → (∀ x y, ν (x*y) = ν (y*x)) →
      (∀ a, σ a = (ρ a + ν a) / 2) → ∀ a, ρ a = σ a) :
    ∃ (M : FiniteModel) (φ : A →⋆ₐ[ℂ] M.algebra.toStarSubalgebra),
      VonNeumannFactor.IsFactor M.algebra ∧ ∀ a, M.trace (φ a) = σ a := by
  let M : FiniteModel :=
    { H := σ.GNS
      algebra := vonNeumannAlgebra σ htr
      trace := vonNeumannTrace σ htr
      normalized := (vonNeumannTrace_one σ htr).trans h1
      cyclic := vonNeumannTrace_cyclic σ htr
      faithful := vonNeumannTrace_faithful σ htr
      normal := vonNeumannTrace_normal_positive σ htr
      finite := vonNeumann_isometry_unitary σ htr }
  refine ⟨M, intoVonNeumann σ htr, ?_, vonNeumannTrace_into σ htr⟩
  intro z hz
  exact ⟨M.trace z, center_scalar σ hext M.trace M.normalized M.cyclic
    (intoVonNeumann σ htr) (vonNeumannTrace_into σ htr) (gns_pairing_separates σ htr) z hz⟩

end SynchronousBinary.Six

/-! A finite factor containing a minimal projection realizes the moments of
every projection family in a single full matrix algebra. -/
namespace SynchronousBinary.Six
open VonNeumannFactor VonNeumannProjection VonNeumannOrder OperatorSupport
open scoped ComplexOrder CStarAlgebra

namespace AtomicFactor
variable (M : FiniteModel) {e : M.algebra.toStarSubalgebra}

private lemma positive_trace_zero (a : M.algebra.toStarSubalgebra) (ha : 0 ≤ a)
    (ht : M.trace a = 0) : a = 0 := by
  have h : CFC.sqrt a = 0 := M.faithful _ (by
    rw [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq,CFC.sqrt_mul_sqrt_self _ ha,ht])
  exact (CFC.sqrt_mul_sqrt_self _ ha).symm.trans (by rw [h,zero_mul])

/-- In a minimal corner every centred selfadjoint element is zero. -/
private lemma centered_selfadjoint (he : IsStarProjection e)
    (minimal : ∀ q : M.algebra.toStarSubalgebra, IsStarProjection q → q ≤ e → q ≠ 0 → q = e)
    (a : M.algebra.toStarSubalgebra) (sa : IsSelfAdjoint a)
    (fix : e*a = a) (zero : M.trace a = 0) : a = 0 := by
  let q := support M.algebra a⁺
  have qp : IsStarProjection q := support_isProjection M.algebra _
  have qa : q*a = a⁺ := by
    have kill : q*a⁻ = 0 := support_mul_zero M.algebra a⁺ a⁻
      (CFC.posPart_nonneg _).isSelfAdjoint (CFC.posPart_mul_negPart a)
    calc
      _ = q*(a⁺-a⁻) := by rw [CFC.posPart_sub_negPart a sa]
      _ = _ := by rw [mul_sub,kill,sub_zero]; exact support_mul M.algebra _
  have aq : a*q = a⁺ := by
    simpa only [star_mul,sa.star_eq,qp.isSelfAdjoint.star_eq,
      (CFC.posPart_nonneg a).isSelfAdjoint.star_eq] using congrArg star qa
  have fix' : e*a⁺ = a⁺ := by rw [←aq,←mul_assoc,fix]
  have small : q ≤ e := leftSupport_minimal ((a⁺ : M.algebra.toStarSubalgebra) : M.H →L[ℂ] M.H) (e : M.H →L[ℂ] M.H)
    (he.map M.algebra.toStarSubalgebra.subtype) (congrArg Subtype.val fix')
  by_cases hz : q = 0
  · rw [hz,zero_mul] at qa
    have eq := CFC.posPart_sub_negPart a sa
    rw [←qa,zero_sub] at eq
    have neg : a⁻ = 0 := positive_trace_zero M _ (CFC.negPart_nonneg a) (by
      have h := congrArg M.trace eq
      rwa [map_neg,zero,neg_eq_zero] at h)
    rw [←eq,neg,neg_zero]
  · rw [minimal q qp small hz,fix] at qa
    exact positive_trace_zero M a (qa.symm ▸ CFC.posPart_nonneg a) zero

private lemma scalar_corner (he : IsStarProjection e)
    (nonzero : M.trace e ≠ 0)
    (minimal : ∀ q : M.algebra.toStarSubalgebra, IsStarProjection q → q ≤ e → q ≠ 0 → q = e)
    (a : M.algebra.toStarSubalgebra) (left : e*a = a) (right : a*e = a) :
    a = (M.trace a / M.trace e) • e := by
  let z := a - (M.trace a / M.trace e) • e
  have lz : e*z = z := by dsimp only [z]; rw [mul_sub,left,mul_smul_comm,he.isIdempotentElem.eq]
  have rz : z*e = z := by dsimp only [z]; rw [sub_mul,right,smul_mul_assoc,he.isIdempotentElem.eq]
  have ls : e*star z = star z := by
    simpa only [star_mul,he.isSelfAdjoint.star_eq] using congrArg star rz
  have tz : M.trace z = 0 := by dsimp only [z]; rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ nonzero,sub_self]
  have sum : z + star z = 0 := centered_selfadjoint M he minimal _
    (IsSelfAdjoint.add_star_self z) (by rw [mul_add,lz,ls]) (by rw [map_add,map_star,tz,star_zero,add_zero])
  have diff : Complex.I • (z-star z) = 0 := centered_selfadjoint M he minimal _
    (by change star _ = _; rw [star_smul,Complex.star_def,Complex.conj_I,star_sub,star_star,neg_smul,←smul_neg,neg_sub])
    (by rw [mul_smul_comm,mul_sub,lz,ls]) (by rw [map_smul,map_sub,map_star,tz,star_zero,sub_zero,smul_zero])
  have eq := sub_eq_zero.mp ((smul_eq_zero.mp diff).resolve_left Complex.I_ne_zero)
  rw [←eq,←two_smul ℂ] at sum
  exact sub_eq_zero.mp ((smul_eq_zero.mp sum).resolve_left (by norm_num))

/-- Each nonzero remainder contains another copy of the minimal projection.
Its trace decreases by exactly the trace of the copy. -/
private lemma copies (factor : IsFactor M.algebra) (he : IsStarProjection e) (ne : e ≠ 0)
    (minimal : ∀ q : M.algebra.toStarSubalgebra, IsStarProjection q → q ≤ e → q ≠ 0 → q = e)
    (n : ℕ) (p : M.algebra.toStarSubalgebra) (hp : IsStarProjection p)
    (bound : (M.trace p).re < n * (M.trace e).re) :
    ∃ (d : ℕ) (v : Fin d → M.algebra.toStarSubalgebra),
      (∀ i, star (v i) * v i = e ∧ v i * e = v i) ∧ (∑ i, v i * star (v i)) = p := by
  induction n generalizing p with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at bound
    exact (not_lt_of_ge (projection_trace_nonneg M.algebra M.trace p hp) bound).elim
  | succ n ih =>
    by_cases p0 : p = 0
    · exact ⟨0,fun _ => 0,by simp,by simp [p0]⟩
    obtain ⟨w,nw,qi,qo,le,small,fix⟩ :=
      nonzero_corner_partial_isometry M.algebra factor p e hp he p0 ne
    have init : star w*w = e := minimal _ qi le (by
      intro hz
      rw [hz,mul_zero] at fix
      exact nw fix.symm)
    have proj := projection_sub M.algebra _ _ hp qo small
    have step : (M.trace (p-w*star w)).re < n * (M.trace e).re := by
      rw [map_sub,M.cyclic w,init,Complex.sub_re]
      rw [Nat.cast_add_one,add_mul,one_mul] at bound
      linarith only [bound]
    obtain ⟨d,v,hv,total⟩ := ih _ proj step
    refine ⟨d+1,Fin.cons w v,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]
        exact ⟨init,init ▸ fix⟩
      · simpa only [Fin.cons_succ] using hv j
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,total]
      abel

/-- Coordinate entries are the scalars of the minimal corner. Inserting the
resolution of the identity gives multiplicativity and the trace formula. -/
private lemma matrix_coordinates (he : IsStarProjection e) (ne : e ≠ 0)
    (nonzero : M.trace e ≠ 0)
    (minimal : ∀ q : M.algebra.toStarSubalgebra, IsStarProjection q → q ≤ e → q ≠ 0 → q = e)
    {d : ℕ} (v : Fin d → M.algebra.toStarSubalgebra)
    (hv : ∀ i, star (v i) * v i = e ∧ v i * e = v i)
    (total : (∑ i, v i * star (v i)) = 1) :
    0 < d ∧ ∃ φ : M.algebra.toStarSubalgebra → Matrix (Fin d) (Fin d) ℂ,
      (∀ a b, φ (a*b) = φ a * φ b) ∧
      (∀ a, φ (star a) = (φ a).conjTranspose) ∧
      (∀ a, M.trace a = (φ a).trace / d) := by
  have sum (a : M.algebra.toStarSubalgebra) :
      M.trace a = ∑ i, M.trace (star (v i)*a*v i) := by
    calc
      _ = M.trace ((∑ i, v i * star (v i))*a) := by rw [total,one_mul]
      _ = _ := by
        rw [Finset.sum_mul,map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc,M.cyclic (v i)]
  have mass : (d : ℂ) * M.trace e = 1 := by
    have h := sum 1
    simp only [M.normalized,mul_one,fun i => (hv i).1,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    exact h.symm
  have dp : 0 < d := Nat.pos_of_ne_zero (fun dz => by
    rw [dz,Nat.cast_zero,zero_mul] at mass
    exact zero_ne_one mass)
  let φ (a : M.algebra.toStarSubalgebra) : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.of (fun i j => M.trace (star (v i)*a*v j) / M.trace e)
  have entry (a : M.algebra.toStarSubalgebra) (i j : Fin d) :
      φ a i j • e = star (v i)*a*v j := by
    symm
    apply scalar_corner M he nonzero minimal
    · have fix : e * star (v i) = star (v i) := by
        simpa only [star_mul,he.isSelfAdjoint.star_eq] using congrArg star (hv i).2
      rw [←mul_assoc,←mul_assoc,fix]
    · rw [mul_assoc,(hv j).2]
  refine ⟨dp,φ,?_,?_,?_⟩
  · intro a b
    ext i j
    apply smul_left_injective ℂ ne
    dsimp only
    rw [entry,Matrix.mul_apply,Finset.sum_smul]
    calc
      _ = star (v i)*a*(∑ k, v k*star (v k))*b*v j := by simp only [total,mul_one,mul_assoc]
      _ = _ := by
        rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        have prod : (φ a i k • e) * (φ b k j • e) = (φ a i k * φ b k j) • e := by
          rw [smul_mul_smul_comm,he.isIdempotentElem.eq]
        rw [←prod,entry,entry]
        simp only [mul_assoc]
  · intro a
    ext i j
    apply smul_left_injective ℂ ne
    dsimp only
    rw [entry,Matrix.conjTranspose_apply]
    simpa only [star_smul,he.isSelfAdjoint.star_eq,star_mul,star_star,mul_assoc]
      using (congrArg star (entry a j i)).symm
  · intro a
    have tr : M.trace a = (φ a).trace * M.trace e := by
      rw [sum]
      change _ = (∑ i,φ a i i) * M.trace e
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [←entry,map_smul,smul_eq_mul]
    rw [tr,eq_div_iff (Nat.cast_ne_zero.mpr dp.ne'),mul_assoc,mul_comm (M.trace e),mass,mul_one]

end AtomicFactor

/-- Projection moments in a finite factor with a minimal projection are
realizable by matrices in one fixed, nonzero dimension. -/
theorem matrixRealizable_of_not_diffuse {I : Type*} (M : FiniteModel)
    (factor : IsFactor M.algebra) (atomic : ¬ Diffuse M.algebra)
    (P : I → M.algebra.toStarSubalgebra) (proj : ∀ i, IsStarProjection (P i)) :
    MatrixRealizable (fun i j => (M.trace (P i * P j)).re) := by
  unfold Diffuse at atomic
  push Not at atomic
  obtain ⟨e,he,ne,minimal⟩ := atomic
  have nonzero : M.trace e ≠ 0 := fun h => ne (AtomicFactor.positive_trace_zero M _ he.nonneg h)
  have pos : 0 < (M.trace e).re := by
    have h := M.trace.map_nonneg he.nonneg
    exact lt_of_le_of_ne h.1 (fun eq => nonzero (Complex.ext eq.symm h.2.symm))
  obtain ⟨n,hn⟩ := exists_nat_gt ((M.trace 1).re / (M.trace e).re)
  obtain ⟨d,v,hv,total⟩ := AtomicFactor.copies M factor he ne minimal n 1
    (IsStarProjection.one _) ((div_lt_iff₀ pos).mp hn)
  obtain ⟨dp,φ,mul,adj,tr⟩ :=
    AtomicFactor.matrix_coordinates M he ne nonzero minimal v hv total
  refine ⟨d,dp,φ ∘ P,?_,?_⟩
  · intro i
    change φ (P i) * φ (P i) = φ (P i) ∧ (φ (P i)).conjTranspose = φ (P i)
    rw [←mul,←adj,(proj i).isIdempotentElem.eq,(proj i).isSelfAdjoint.star_eq]
    exact ⟨rfl,rfl⟩
  · funext i j
    change (M.trace (P i * P j)).re = (Matrix.trace (φ (P i)*φ (P j))).re / d
    rw [tr,mul,Complex.div_natCast_re]
end SynchronousBinary.Six
