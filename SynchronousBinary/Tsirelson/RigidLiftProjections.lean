import SynchronousBinary.Tsirelson.RigidUniformQuotient
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection

/-! Lifting a partition of unity from a norm reduced product. A cutoff with
a plateau is exactly a projection on every sufficiently late coordinate. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid.Reduction
open Filter
open scoped Topology CStarAlgebra

variable {B : Type*} [CStarAlgebra B]

lemma contraction_fixed_zero {X Y : B} (he : X*Y=Y) (h : ‖X‖ < 1) : Y=0 := by
  by_contra hn
  have ht : ‖X*Y‖ < ‖Y‖ := (norm_mul_le _ _).trans_lt
    (by simpa only [one_mul] using mul_lt_mul_of_pos_right h (norm_pos_iff.mpr hn))
  rw [he] at ht
  exact lt_irrefl _ ht

def cutoff (x : ℝ) := max 0 (min 1 (3*x-1))
def middle (x : ℝ) := 5*(x-x*x)

lemma cutoff_cont : Continuous cutoff := by unfold cutoff; fun_prop

lemma cutoff_support (x : ℝ) :
    x*(cutoff x / max x (1/3)) = cutoff x := by
  by_cases h : x ≤ 1/3
  · have hz : cutoff x = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    rw [hz,zero_div,mul_zero]
  rw [max_eq_left (le_of_not_ge h),mul_div_cancel₀ _ (by linarith : x ≠ 0)]

lemma cutoff_inside (x : ℝ) (h : |middle x| < 1) : cutoff x * cutoff x = cutoff x := by
  by_cases h₁ : x ≤ 1/3
  · have hz : cutoff x = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    rw [hz,zero_mul]
  by_cases h₂ : 2/3 ≤ x
  · have ho : cutoff x = 1 := by
      unfold cutoff; rw [min_eq_left (by linarith : 1 ≤ 3*x-1),max_eq_right zero_le_one]
    rw [ho,one_mul]
  have hm := (abs_lt.mp h).2
  unfold middle at hm
  nlinarith

lemma cutoff_left {D X : B} (h : X * D = 0) : X * cfc cutoff D = 0 := by
  let k (t : ℝ) := cutoff t / max t (1/3)
  have hk : Continuous k := cutoff_cont.div (by fun_prop)
    (fun t => ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3) (le_max_right t _)))
  by_cases hd : IsSelfAdjoint D
  · have he : D * cfc k D = cfc cutoff D := by
      have h := cfc_mul (fun t : ℝ => t) k D continuous_id.continuousOn hk.continuousOn
      rw [cfc_id' ℝ D hd] at h
      rw [← h]
      exact cfc_congr fun x _ => cutoff_support x
    rw [← he,← mul_assoc,h,zero_mul]
  · rw [cfc_apply_of_not_predicate D hd,mul_zero]

lemma cutoff_proj (D : B) (hd : IsSelfAdjoint D) (hh : ‖cfc middle D‖ < 1) :
    IsStarProjection (cfc cutoff D) := by
  refine ⟨?_,IsSelfAdjoint.cfc⟩
  change cfc cutoff D * cfc cutoff D = _
  rw [← cfc_mul _ _ D cutoff_cont.continuousOn cutoff_cont.continuousOn]
  apply cfc_congr
  intro x hx
  apply cutoff_inside
  rw [← Real.norm_eq_abs]
  have he : Continuous middle := by unfold middle; fun_prop
  exact (norm_apply_le_norm_cfc middle D hx he.continuousOn hd).trans_lt hh

lemma cutoff_on_proj {P : B} (hp : IsStarProjection P) : cfc cutoff P = P := by
  refine Eq.trans (b := cfc (fun t : ℝ => t) P) ?_ (cfc_id' ℝ P hp.isSelfAdjoint)
  apply cfc_congr
  intro x hx
  rcases hp.isIdempotentElem.spectrum_subset ℝ hx with h | h
  · change x = 0 at h; rw [h]; norm_num [cutoff]
  · change x = 1 at h; rw [h]; norm_num [cutoff]

variable (A : ℕ → Type*) [∀ i, CStarAlgebra (A i)] [∀ i, Nontrivial (A i)]

lemma ev_null {a : ProdAlg A} (ha : π A a = 0) :
    ∀ᶠ i in atTop, ‖ev A i a‖ < 1 := by
  have hh : ‖mk A a‖ < 1 := by change ‖π A a‖ < 1; rw [ha,norm_zero]; exact zero_lt_one
  exact eventual_bound A a hh

lemma ev_cutoff (a : ProdAlg A) (ha : IsSelfAdjoint a) (hp : IsStarProjection (π A a)) :
    π A (cfc cutoff a) = π A a ∧ ∀ᶠ i in atTop, IsStarProjection (ev A i (cfc cutoff a)) := by
  have hc : Continuous middle := by unfold middle; fun_prop
  have hz : π A (cfc middle a) = 0 := by
    rw [(π A).map_cfc middle a hc.continuousOn (map_continuous _) ha (ha.map _)]
    refine Eq.trans (b := cfc (fun _ : ℝ => 0) (π A a)) ?_ (cfc_const_zero ℝ _)
    apply cfc_congr
    intro x hx
    rcases hp.isIdempotentElem.spectrum_subset ℝ hx with h | h
    · change x = 0 at h; rw [h]; norm_num [middle]
    · change x = 1 at h; rw [h]; norm_num [middle]
  constructor
  · rw [(π A).map_cfc cutoff a cutoff_cont.continuousOn (map_continuous _) ha (ha.map _),
      cutoff_on_proj hp]
  · filter_upwards [ev_null A hz] with i hi
    rw [(ev A i).map_cfc cutoff a cutoff_cont.continuousOn (map_continuous _) ha (ha.map _)]
    rw [(ev A i).map_cfc middle a hc.continuousOn (map_continuous _) ha (ha.map _)] at hi
    exact cutoff_proj _ (ha.map _) hi

lemma sa_lift {x : Q A} (hx : IsSelfAdjoint x) :
    ∃ a : ProdAlg A, IsSelfAdjoint a ∧ π A a = x := by
  obtain ⟨a,ha⟩ := surj A x
  change π A a = x at ha
  refine ⟨realPart a,(realPart a).property,?_⟩
  rw [map_realPart,ha,realPart_apply_coe,hx.star_eq]
  module

variable {ι : Type*}

def OrthogonalOn (s : Finset ι) (P : ι → B) : Prop :=
  (∀ i ∈ s, IsStarProjection (P i)) ∧
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P i * P j = 0

lemma OrthogonalOn.left {s : Finset ι} {P : ι → B} (h : OrthogonalOn s P)
    (i : ι) (hi : i ∈ s) : P i * (1-∑ j ∈ s, P j) = 0 := by
  classical
  rw [mul_sub,mul_one,Finset.mul_sum,Finset.sum_eq_single_of_mem i hi,
    (h.1 i hi).isIdempotentElem.eq,sub_self]
  intro j hj hn
  exact h.2 i hi j hj (Ne.symm hn)

lemma OrthogonalOn.insert [DecidableEq ι] {s : Finset ι} {P : ι → B} (h : OrthogonalOn s P)
    {j : ι} (hj : j ∉ s) {Y : B} (hy : IsStarProjection Y)
    (hz : ∀ i ∈ s, P i * Y = 0) : OrthogonalOn (insert j s) (Function.update P j Y) := by
  constructor
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | h'
    · simpa using hy
    · simpa only [Function.update_of_ne (show i ≠ j from fun e => hj (e ▸ h'))] using h.1 i h'
  · intro i hi k hk hne
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · have hk' := (Finset.mem_insert.mp hk).resolve_left (Ne.symm hne)
      rw [Function.update_self,Function.update_of_ne (Ne.symm hne)]
      simpa only [star_mul,hy.isSelfAdjoint.star_eq,(h.1 k hk').isSelfAdjoint.star_eq,
        star_zero] using congrArg star (hz k hk')
    · rw [Function.update_of_ne (show i ≠ j from fun e => hj (e ▸ hi'))]
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · rw [Function.update_self,hz i hi']
      · rw [Function.update_of_ne (show k ≠ j from fun e => hj (e ▸ hk'))]
        exact h.2 i hi' k hk' hne

theorem lift_finite (E : ι → Q A) (hp : ∀ i, IsStarProjection (E i))
    (ho : ∀ i j, i ≠ j → E i * E j = 0) (s : Finset ι) :
    ∃ P : ι → ProdAlg A, (∀ j ∈ s, π A (P j) = E j) ∧
      ∀ᶠ k in atTop, OrthogonalOn s (fun i => ev A k (P i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp,Eventually.of_forall (by simp [OrthogonalOn])⟩
  | @insert j s hj ih =>
    obtain ⟨P,hP,horth⟩ := ih
    obtain ⟨a,ha,he⟩ := sa_lift A (hp j).isSelfAdjoint
    let B := 1 - ∑ i ∈ s, P i
    let X := B * a * star B
    have hx : IsSelfAdjoint X := by
      simp only [X,IsSelfAdjoint,star_mul,star_star,ha.star_eq,mul_assoc]
    have hbe : π A B * E j = E j := by
      rw [show B = 1 - ∑ i ∈ s, P i by rfl,map_sub,map_one,map_sum,sub_mul,
        one_mul,Finset.sum_mul]
      rw [Finset.sum_eq_zero,sub_zero]
      intro i hi
      rw [hP i hi,ho i j (fun e => hj (e ▸ hi))]
    have hbe' : E j * star (π A B) = E j := by
      simpa only [star_mul,(hp j).isSelfAdjoint.star_eq] using congrArg star hbe
    have hx' : π A X = E j := by
      dsimp only [X]; rw [map_mul,map_mul,he,hbe,map_star,hbe']
    have hcut := ev_cutoff A X hx (hx'.symm ▸ hp j)
    refine ⟨Function.update P j (cfc cutoff X),?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · rw [Function.update_self,hcut.1,hx']
      · rw [Function.update_of_ne (show i ≠ j from fun e => hj (e ▸ hi')),hP i hi']
    · filter_upwards [horth,hcut.2] with k hk hq
      have hmap : (fun i => ev A k (Function.update P j (cfc cutoff X) i)) =
          Function.update (fun i => ev A k (P i)) j (ev A k (cfc cutoff X)) := by
        funext i; by_cases e : i = j <;> simp [e]
      rw [hmap]
      apply hk.insert hj hq
      intro i hi
      rw [(ev A k).map_cfc cutoff X cutoff_cont.continuousOn (map_continuous _) hx (hx.map _)]
      apply cutoff_left
      have hb : ev A k (P i) * ev A k B = 0 := by
        dsimp [B]; rw [map_sub,map_one,map_sum]
        exact hk.left i hi
      dsimp only [X]
      rw [map_mul,map_mul,← mul_assoc,← mul_assoc,hb,zero_mul,zero_mul]

end SynchronousBinary.Tsirelson.Rigid.Reduction
