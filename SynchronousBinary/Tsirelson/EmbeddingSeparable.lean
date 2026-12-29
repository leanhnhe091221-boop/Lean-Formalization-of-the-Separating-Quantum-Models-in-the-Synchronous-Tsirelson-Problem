import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.SetTheory.Cardinal.Free
import Mathlib.Tactic.Linarith

/-! §17. Countable unitary subgroups in the tracial two-norm.

Normality is expressed intrinsically by convergence along bounded,
increasing nets of positive elements. The norm on normal functionals is
the operator norm inherited from the Banach dual. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

namespace SynchronousBinary.Tsirelson
open TopologicalSpace
open scoped ComplexOrder

variable {A : Type*} [CStarAlgebra A] [PartialOrder A]

/-- Order continuity of a bounded complex linear functional. -/
def OrderNormal (φ : A →L[ℂ] ℂ) : Prop :=
  ∀ (s : Set A), s.Nonempty → DirectedOn (· ≤ ·) s → (∀ a ∈ s, 0 ≤ a) →
    ∀ S, IsLUB s S → ∀ ε : ℝ, 0 < ε → ∃ a ∈ s, ∀ b ∈ s, a ≤ b → ‖φ S - φ b‖ < ε

/-- Separability of the space of normal functionals in the dual norm. -/
def SeparablePredual (A : Type*) [CStarAlgebra A] [PartialOrder A] : Prop :=
  SeparableSpace {φ : A →L[ℂ] ℂ // OrderNormal φ}

/-- For positive functionals, normality in terms of order suprema. -/
def NormalTrace (τ : A →ₚ[ℂ] ℂ) : Prop :=
  ∀ (s : Set A), s.Nonempty → DirectedOn (· ≤ ·) s → (∀ a ∈ s, 0 ≤ a) →
    ∀ S, IsLUB s S → IsLUB ((fun a => (τ a).re) '' s) (τ S).re

/-- Separability of the unitary group for the two-norm. -/
def UnitarySeparable (τ : A →ₚ[ℂ] ℂ) : Prop :=
  ∃ v : ℕ → unitary A, ∀ u : unitary A, ∀ ε : ℝ, 0 < ε →
    ∃ n, (τ (star (u.val - (v n).val) * (u.val - (v n).val))).re < ε

private theorem dense_subsequence {X Y : Type*} [Nonempty X] [PseudoMetricSpace Y]
    [SeparableSpace Y] (f : X → Y) : ∃ v : ℕ → X, ∀ x, ∀ ε : ℝ, 0 < ε →
      ∃ n, dist (f x) (f (v n)) < ε := by
  obtain ⟨u,hu⟩ := exists_dense_seq (Set.range f)
  choose v hv using fun n => (u n).property
  refine ⟨v,fun x ε hε => ?_⟩
  obtain ⟨n,hn⟩ := Metric.denseRange_iff.mp hu ⟨f x,x,rfl⟩ ε hε
  exact ⟨n,by rw [hv]; exact hn⟩

variable [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ)

theorem UnitarySeparable.of_GNS (hsep : SeparableSpace τ.GNS) : UnitarySeparable τ := by
  let f : unitary A → τ.GNS := fun u => (τ.toPreGNS u.val : τ.GNS)
  obtain ⟨v,hv⟩ := dense_subsequence f
  refine ⟨v,fun u ε hε => ?_⟩
  obtain ⟨n,hn⟩ := hv u (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  refine ⟨n,?_⟩
  change dist (τ.toPreGNS u.val : τ.GNS) (τ.toPreGNS (v n).val : τ.GNS) < _ at hn
  rw [UniformSpace.Completion.dist_eq, dist_eq_norm, ←map_sub,
    PositiveLinearMap.preGNS_norm_def, PositiveLinearMap.ofPreGNS_toPreGNS] at hn
  exact lt_of_not_ge fun h => hn.not_ge (Real.sqrt_le_sqrt h)

namespace Predual

/-- The normal functional corresponding to a unitary. -/
def coeff (u : unitary A) : A →L[ℂ] ℂ :=
  (⟨τ.toLinearMap, map_continuous τ⟩ : A →L[ℂ] ℂ).comp (ContinuousLinearMap.mul ℂ A (star u.val))

theorem coeff_apply (u : unitary A) (x : A) : coeff τ u x = τ (star u.val * x) := rfl

theorem coeff_bound (htr : ∀ a b, τ (a*b)=τ (b*a)) (u : unitary A) {x : A} (hx : 0 ≤ x) :
    ‖coeff τ u x‖ ≤ (τ x).re := by
  let r := CFC.sqrt x
  have hrr : r * r = x := CFC.sqrt_mul_sqrt_self x hx
  have hr : star r = r := (CFC.sqrt_nonneg x).isSelfAdjoint.star_eq
  have hu : star u.val * u.val = 1 := u.property.1
  have he : star (u.val*r) * (u.val*r) = x := by
    rw [star_mul,hr,mul_assoc,←mul_assoc (star u.val),hu,one_mul,hrr]
  have ht : τ (star (u.val*r) * r) = coeff τ u x := by
    rw [star_mul,hr,mul_assoc,htr r, mul_assoc,hrr,coeff_apply]
  have h := norm_inner_le_norm (𝕜 := ℂ) (τ.toPreGNS (u.val*r)) (τ.toPreGNS r)
  simp only [PositiveLinearMap.preGNS_inner_def, PositiveLinearMap.preGNS_norm_def,
    PositiveLinearMap.ofPreGNS_toPreGNS, he, ht, hr, hrr] at h
  rwa [←sq, Real.sq_sqrt (Complex.nonneg_iff.mp (τ.map_nonneg hx)).1] at h

theorem coeff_normal (htr : ∀ a b, τ (a*b)=τ (b*a)) (hn : NormalTrace τ)
    (u : unitary A) : OrderNormal (coeff τ u) := by
  intro s hs hd hp S hS ε hε
  obtain ⟨_,⟨a,ha,rfl⟩,ht,_⟩ :=
    (hn s hs hd hp S hS).exists_between (sub_lt_self (τ S).re hε)
  refine ⟨a,ha,fun b hb hab => ?_⟩
  rw [←map_sub]
  apply (coeff_bound τ htr u (sub_nonneg.mpr (hS.1 hb))).trans_lt
  rw [map_sub,Complex.sub_re]
  have hm := (Complex.nonneg_iff.mp (τ.map_nonneg (sub_nonneg.mpr hab))).1
  rw [map_sub,Complex.sub_re] at hm
  linarith

theorem distance_bound (hτ : τ 1 = 1) (u v : unitary A) :
    (τ (star (u.val-v.val) * (u.val-v.val))).re ≤ 2 * ‖coeff τ u - coeff τ v‖ := by
  have : Nontrivial A := ⟨1,0,fun he => by rw [he,map_zero] at hτ; exact zero_ne_one hτ⟩
  have he (x : A) : (coeff τ u - coeff τ v) x = τ (star (u.val-v.val) * x) := by
    rw [sub_apply, coeff_apply, coeff_apply, star_sub, sub_mul, map_sub]
  have hb : ‖u.val-v.val‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [CStarRing.norm_coe_unitary, CStarRing.norm_coe_unitary, one_add_one_eq_two]
  rw [←he, mul_comm (2 : ℝ)]
  exact (Complex.re_le_norm _).trans (((coeff τ u - coeff τ v).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _)))

end Predual

theorem UnitarySeparable.of_predual (hτ : τ 1 = 1) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (hn : NormalTrace τ) (hsep : SeparablePredual A) : UnitarySeparable τ := by
  let f : unitary A → {φ : A →L[ℂ] ℂ // OrderNormal φ} :=
    fun u => ⟨Predual.coeff τ u, Predual.coeff_normal τ htr hn u⟩
  unfold SeparablePredual at hsep
  obtain ⟨v,hv⟩ := dense_subsequence f
  refine ⟨v,fun u ε hε => ?_⟩
  obtain ⟨n,hn⟩ := hv u (ε/2) (half_pos hε)
  refine ⟨n,(Predual.distance_bound τ hτ u (v n)).trans_lt ?_⟩
  change dist (Predual.coeff τ u) (Predual.coeff τ (v n)) < ε/2 at hn
  rw [dist_eq_norm] at hn
  linarith

omit [StarOrderedRing A] in
/-- Adjoin the scalar i and take the subgroup generated by the countable
dense sequence. Centrality holds in this subgroup. -/
theorem UnitarySeparable.subgroup (hsep : UnitarySeparable τ) :
    ∃ G : Subgroup (unitary A), Countable G ∧
      (∃ z : G, (∀ u, z*u=u*z) ∧ (G.subtype z).val = Complex.I • (1 : A)) ∧
      ∀ u : unitary A, ∀ ε : ℝ, 0 < ε → ∃ g : G,
        (τ (star (u.val - (G.subtype g).val) * (u.val - (G.subtype g).val))).re < ε := by
  obtain ⟨v,hv⟩ := hsep
  let j : unitary A := ⟨Complex.I • (1 : A), by
    constructor <;> simp [star_smul,smul_smul]⟩
  let f : FreeGroup (Option ℕ) →* unitary A := FreeGroup.lift (fun x => x.elim j v)
  let G := f.range
  have hj : j ∈ G := ⟨FreeGroup.of none,FreeGroup.lift_apply_of⟩
  have hm (n) : v n ∈ G := ⟨FreeGroup.of (some n),FreeGroup.lift_apply_of⟩
  refine ⟨G, (Set.countable_range f).to_subtype, ⟨⟨j,hj⟩,?_,rfl⟩,?_⟩
  · intro u
    apply Subtype.ext
    apply Subtype.ext
    change (Complex.I • (1 : A)) * u.val.val = u.val.val * (Complex.I • (1 : A))
    rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  · intro u ε hε
    obtain ⟨n,hn⟩ := hv u ε hε
    exact ⟨⟨v n,hm n⟩,hn⟩

end SynchronousBinary.Tsirelson
