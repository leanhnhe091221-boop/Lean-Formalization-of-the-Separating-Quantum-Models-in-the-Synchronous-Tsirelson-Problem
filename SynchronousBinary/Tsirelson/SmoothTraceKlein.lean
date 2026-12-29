import SynchronousBinary.Tsirelson.SmoothTracePartition
import SynchronousBinary.TracialSequenceTrace
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-! A supporting-line inequality for two possibly noncommuting inputs,
proved directly in the C*-algebra using a finite partition of unity. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.SmoothTrace
open scoped ComplexOrder
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {X Y : B} (τ : B →ₚ[ℂ] ℂ) (ht : ∀ x y, τ (x*y) = τ (y*x))

def realTr : B →ₗ[ℝ] ℝ where
  toFun x := (τ x).re
  map_add' x y := by rw [map_add,Complex.add_re]
  map_smul' c x := by
    rw [←Complex.coe_smul,map_smul,smul_eq_mul,Complex.re_ofReal_mul]
    rfl

omit [StarOrderedRing B] in
lemma tr_mono (h : X ≤ Y) : realTr τ X ≤ realTr τ Y :=
  (Complex.le_def.mp (τ.monotone h)).1

include ht in
lemma tr_product (hX : 0 ≤ X) (hY : 0 ≤ Y) : 0 ≤ realTr τ (X*Y) := by
  obtain ⟨s,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX
  change 0 ≤ (τ _).re
  rw [mul_assoc,ht]
  exact (Complex.nonneg_iff.mp (τ.map_nonneg (star_right_conjugate_nonneg hY s))).1

include ht in
lemma tr_mul_mono {Z : B} (h : X ≤ Y) (hz : 0 ≤ Z) :
    realTr τ (X*Z) ≤ realTr τ (Y*Z) := by
  have he := tr_product τ ht (sub_nonneg.mpr h) hz
  rwa [sub_mul,map_sub,sub_nonneg] at he

def ev (hx : IsSelfAdjoint X) (hs : spectrum ℝ X ⊆ Interval) : Fn →⋆ₐ[ℝ] B :=
  cfcHomSuperset hx hs

lemma ev_mono (hx : IsSelfAdjoint X) (hs : spectrum ℝ X ⊆ Interval) {a b : Fn}
    (h : a ≤ b) : ev hx hs a ≤ ev hx hs b := by
  unfold ev cfcHomSuperset
  apply cfcHom_mono
  exact fun x => h ⟨x.val,hs x.property⟩

lemma ev_nonneg (hx : IsSelfAdjoint X) (hs : spectrum ℝ X ⊆ Interval) {a : Fn}
    (h : 0 ≤ a) : 0 ≤ ev hx hs a := by
  simpa only [map_zero] using ev_mono hx hs h

omit [PartialOrder B] [StarOrderedRing B] in
lemma ev_coord (hx : IsSelfAdjoint X) (hs : spectrum ℝ X ⊆ Interval) : ev hx hs coord = X :=
  cfcHom_id (R := ℝ) hx

def restricted {f : ℝ → ℝ} (hf : ContinuousOn f Interval) : Fn :=
  ⟨Interval.domRestrict f,continuousOn_iff_continuous_domRestrict.mp hf⟩

omit [PartialOrder B] [StarOrderedRing B] in
lemma ev_apply (hx : IsSelfAdjoint X) (hs : spectrum ℝ X ⊆ Interval)
    {f : ℝ → ℝ} (hf : ContinuousOn f Interval) : ev hx hs (restricted hf) = cfc f X := by
  rw [cfc_apply f X hx (hf.mono hs)]
  rfl

include ht in
lemma klein_approx (hx : IsSelfAdjoint X) (hy : IsSelfAdjoint Y)
    (hx' : spectrum ℝ X ⊆ Interval) (hy' : spectrum ℝ Y ⊆ Interval)
    (a b g : Fn) (h : ∀ s t : Interval, a s + b s * t.val ≤ g t)
    {ε : ℝ} (he : 0 < ε) :
    realTr τ (ev hy hy' a) + realTr τ (ev hy hy' b * X) - ε * realTr τ (1 + X)
      ≤ realTr τ (ev hx hx' g) := by
  obtain ⟨s,ρ,hρ,hone,ha,hb⟩ := finite_approx a b he
  have hX : 0 ≤ X := by
    rw [←ev_coord hx hx']
    exact ev_nonneg hx hx' (fun t => t.property.1)
  let E := ev hy hy'
  let G := ev hx hx' g
  have hlocal (i : ↥s) :
      realTr τ (a i.val • E (ρ i)) + realTr τ ((b i.val • E (ρ i)) * X)
        ≤ realTr τ (E (ρ i) * G) := by
    have hi : a i.val • (1:Fn) + b i.val • coord ≤ g := by
      intro t
      change a i.val * 1 + b i.val * t.val ≤ g t
      rw [mul_one];exact h i.val t
    have hi' := ev_mono hx hx' hi
    rw [map_add,map_smul,map_one,map_smul,ev_coord] at hi'
    have hp := tr_product τ ht (ev_nonneg hy hy' (hρ i)) (sub_nonneg.mpr hi')
    rw [mul_sub,mul_add,mul_smul_comm,mul_one,mul_smul_comm,map_sub,map_add,
      sub_nonneg,←smul_mul_assoc] at hp
    exact hp
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlocal i)
  have hc : ∑ i, E (ρ i) = 1 := by rw [←map_sum,hone,map_one]
  rw [Finset.sum_add_distrib,←map_sum,←map_sum,←map_sum,←Finset.sum_mul,←Finset.sum_mul,
    hc,one_mul] at hsum
  have ha' := tr_mono τ (ev_mono hy hy' ha)
  have hb' := tr_mul_mono τ ht (ev_mono hy hy' hb) hX
  simp only [map_sub,map_smul,map_one,map_sum,sub_mul,smul_mul_assoc,one_mul,smul_eq_mul]
    at ha' hb'
  unfold E G at hsum
  simp only [map_sum,map_smul,smul_eq_mul] at hsum
  rw [map_add (realTr τ) 1 X]
  linarith only [hsum,ha',hb']

open Filter Topology

include ht in
theorem klein (hx : IsSelfAdjoint X) (hy : IsSelfAdjoint Y)
    (hx' : spectrum ℝ X ⊆ Interval) (hy' : spectrum ℝ Y ⊆ Interval)
    (a b g : Fn) (h : ∀ s t : Interval, a s + b s * t.val ≤ g t) :
    realTr τ (ev hy hy' a) + realTr τ (ev hy hy' b * X) ≤ realTr τ (ev hx hx' g) := by
  have hc : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl := le_of_tendsto
    ((tendsto_const_nhds (x := realTr τ (ev hy hy' a) + realTr τ (ev hy hy' b * X))).sub
      (hc.mul_const (realTr τ (1+X))))
    (eventually_mem_nhdsWithin.mono fun ε he => klein_approx τ ht hx hy hx' hy' a b g h he)
  simpa using hl

omit [StarOrderedRing B] in
include ht in
theorem conjugate (u : unitary B) (X : B) (f : ℝ → ℝ)
    (hx : IsSelfAdjoint X) (hf : ContinuousOn f (spectrum ℝ X)) :
    τ (cfc f ((u:B)*X*star (u:B))) = τ (cfc f X) := by
  let φ := Unitary.conjStarAlgAut ℂ B u
  have hφ : Continuous (φ : B → B) := by
    change Continuous (fun x => (u:B)*x*star (u:B))
    fun_prop
  have he := StarAlgHomClass.map_cfc (S := ℂ) φ f X hf hφ hx (hx.conjugate (u:B))
  change τ (cfc f (φ X)) = _
  rw [←he]
  change τ ((u:B) * cfc f X * star (u:B)) = _
  rw [ht,←mul_assoc,Unitary.coe_star_mul_self,one_mul]

omit [PartialOrder B] [StarOrderedRing B] in
theorem gradient_bound (_hy : IsSelfAdjoint Y) (hy' : spectrum ℝ Y ⊆ Interval)
    {g : ℝ → ℝ} {σ : ℝ} (_hg : ContinuousOn g Interval) (hgb : ∀ s ∈ Interval, |g s| ≤ σ) :
    ‖cfc g Y‖ ≤ σ := by
  have hs := (abs_nonneg _).trans (hgb 0 (by norm_num [Interval]))
  exact norm_cfc_le hs fun x hx => by rw [Real.norm_eq_abs];exact hgb _ (hy' hx)

end SynchronousBinary.Tsirelson.SmoothTrace
