import SynchronousBinary.Tsirelson.RigidAmplification
import Mathlib.Analysis.CStarAlgebra.lpSpace
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The norm reduced product of a sequence of (possibly different) unital
C⋆-algebras. The ideal is convergence to zero along the ordinary sequence. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid.Reduction
open Filter
open scoped Topology ENNReal

variable (A : ℕ → Type*) [∀ i, CStarAlgebra (A i)] [∀ i, Nontrivial (A i)]
abbrev ProdAlg := lp A ∞
scoped instance prodCStar : CStarAlgebra (ProdAlg A) := {}

def ev (i : ℕ) : ProdAlg A →⋆ₐ[ℂ] A i where
  toFun x := x i
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_star' _ := rfl
  commutes' _ := rfl

omit [∀ i, Nontrivial (A i)] in
lemma bound (a : ProdAlg A) (i : ℕ) : ‖a i‖ ≤ ‖a‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero a i

def null : Ideal (ProdAlg A) where
  carrier a := Tendsto (fun i => ‖a i‖) atTop (𝓝 0)
  zero_mem' := by
    change Tendsto (fun i => ‖(0 : A i)‖) atTop (𝓝 0)
    simp only [norm_zero]; exact tendsto_const_nhds
  add_mem' := by
    intro a b ha hb
    have h := ha.add hb
    rw [zero_add] at h
    exact squeeze_zero (fun _ => norm_nonneg _) (fun i => norm_add_le (a i) (b i)) h
  smul_mem' := by
    intro b a ha
    have h := ha.const_mul ‖b‖
    rw [mul_zero] at h
    apply squeeze_zero (fun _ => norm_nonneg _) _ h
    intro i
    exact (norm_mul_le (b i) (a i)).trans
      (mul_le_mul_of_nonneg_right (bound A b i) (norm_nonneg _))

instance null_twoSided : (null A).IsTwoSided where
  mul_mem_of_left b ha := by
    rename_i a
    change Tendsto (fun i => ‖a i‖) atTop (𝓝 0) at ha
    have h := ha.mul_const ‖b‖
    rw [zero_mul] at h
    apply squeeze_zero (fun _ => norm_nonneg _) _ h
    intro i
    exact (norm_mul_le (a i) (b i)).trans
      (mul_le_mul_of_nonneg_left (bound A b i) (norm_nonneg _))

lemma null_star (a : ProdAlg A) (ha : a ∈ null A) : star a ∈ null A := by
  change Tendsto (fun i => ‖a i‖) atTop (𝓝 0) at ha
  change Tendsto (fun i => ‖star (a i)‖) atTop (𝓝 0)
  simpa only [norm_star] using ha

instance null_closed : IsClosed (null A : Set (ProdAlg A)) := by
  apply isClosed_of_closure_subset
  intro a ha
  change Tendsto (fun i => ‖a i‖) atTop (𝓝 0)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨b,hb,h⟩ := Metric.mem_closure_iff.mp ha (ε/2) (half_pos hε)
  rw [dist_eq_norm] at h
  change Tendsto (fun i => ‖b i‖) atTop (𝓝 0) at hb
  filter_upwards [hb.eventually (gt_mem_nhds (half_pos hε))] with i hi
  rw [Real.dist_eq,sub_zero,abs_norm]
  have he : ‖a i - b i‖ < ε/2 := lt_of_le_of_lt (bound A (a-b) i) h
  change ‖b i‖ < ε/2 at hi
  linarith [norm_le_norm_sub_add (a i) (b i)]

abbrev Q := ProdAlg A ⧸ null A

def mk : ProdAlg A →+* Q A := Ideal.Quotient.mk _

lemma surj : Function.Surjective (mk A) := Ideal.Quotient.mk_surjective

lemma eq_iff (a b : ProdAlg A) :
    mk A a = mk A b ↔ Tendsto (fun i => ‖a i-b i‖) atTop (𝓝 0) :=
  Ideal.Quotient.eq

instance starQ : Star (Q A) where
  star := Quotient.lift (fun a => mk A (star a)) (by
    intro a b h
    apply Ideal.Quotient.eq.mpr
    rw [← star_sub a b]
    exact null_star A (a-b) ((Submodule.quotientRel_def _).mp h))

@[simp] lemma mk_star (a : ProdAlg A) : star (mk A a) = mk A (star a) := rfl

instance starRingQ : StarRing (Q A) where
  star_involutive x := by obtain ⟨a,rfl⟩ := surj A x; simp only [mk_star,star_star]
  star_mul x y := by
    obtain ⟨a,rfl⟩ := surj A x
    obtain ⟨b,rfl⟩ := surj A y
    rw [← map_mul,mk_star,star_mul,map_mul,mk_star,mk_star]
  star_add x y := by
    obtain ⟨a,rfl⟩ := surj A x
    obtain ⟨b,rfl⟩ := surj A y
    rw [← map_add,mk_star,star_add,map_add,mk_star,mk_star]

instance starModuleQ : StarModule ℂ (Q A) where
  star_smul z x := by
    obtain ⟨a,rfl⟩ := surj A x
    change mk A (star (z • a)) = mk A (star z • star a)
    rw [star_smul]

def π : ProdAlg A →⋆ₐ[ℂ] Q A where
  __ := mk A
  commutes' _ := rfl
  map_star' _ := rfl

lemma eventual_bound (a : ProdAlg A) {r : ℝ} (hr : ‖mk A a‖ < r) :
    ∀ᶠ i in atTop, ‖a i‖ < r := by
  let ε := (r - ‖mk A a‖)/2
  have hε : 0 < ε := half_pos (sub_pos.mpr hr)
  obtain ⟨b,hb,h⟩ := Submodule.Quotient.norm_mk_lt (mk A a) hε
  have hz := (eq_iff A a b).mp hb.symm
  filter_upwards [hz.eventually (gt_mem_nhds hε)] with i hi
  change ‖a i-b i‖ < ε at hi
  dsimp [ε] at h hi
  linarith [norm_le_norm_sub_add (a i) (b i),bound A b i]

lemma of_eventual (a : ProdAlg A) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ᶠ i in atTop, ‖a i‖ ≤ r) : ‖mk A a‖ ≤ r := by
  classical
  let f : ∀ i, A i := fun i => if ‖a i‖ ≤ r then a i else 0
  have hf (i : ℕ) : ‖f i‖ ≤ r := by
    dsimp only [f]; split
    · assumption
    · rwa [norm_zero]
  let b : ProdAlg A := ⟨f,memℓp_infty ⟨r,by rintro _ ⟨i,rfl⟩; exact hf i⟩⟩
  have he : mk A a = mk A b := by
    apply (eq_iff A a b).mpr
    apply tendsto_const_nhds.congr'
    filter_upwards [h] with i hi
    change 0 = ‖a i - f i‖
    rw [show f i = a i from if_pos hi,sub_self,norm_zero]
  rw [he]
  exact (Submodule.Quotient.norm_mk_le (null A) b).trans (lp.norm_le_of_forall_le hr hf)

instance normedRingQ : NormedRing (Q A) where
  dist_eq := dist_eq_norm_neg_add
  norm_mul_le x y := by
    obtain ⟨a,rfl⟩ := surj A x
    obtain ⟨b,rfl⟩ := surj A y
    rw [← map_mul]
    by_contra! h
    have ht : Tendsto (fun t : ℝ => (‖mk A a‖+t)*(‖mk A b‖+t)) (𝓝[>] 0)
        (𝓝 (‖mk A a‖*‖mk A b‖)) := by
      have h₁ := (continuous_const (y := ‖mk A a‖)).add continuous_id
      have h₂ := (continuous_const (y := ‖mk A b‖)).add continuous_id
      simpa using! ((h₁.mul h₂).continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
    obtain ⟨t,hpos,hlt⟩ := (eventually_mem_nhdsWithin.and
      (ht.eventually (gt_mem_nhds h))).exists
    change 0 < t at hpos
    apply (not_le_of_gt hlt)
    apply of_eventual A _ (by positivity)
    filter_upwards [eventual_bound A a (lt_add_of_pos_right _ hpos),
      eventual_bound A b (lt_add_of_pos_right _ hpos)] with i hi hj
    exact (norm_mul_le (a i) (b i)).trans
      (mul_le_mul hi.le hj.le (norm_nonneg _) (by positivity))

instance normedAlgebraQ : NormedAlgebra ℂ (Q A) :=
  { Submodule.Quotient.normedSpace (null A) ℂ, Ideal.Quotient.algebra ℂ with }

instance cstarRingQ : CStarRing (Q A) where
  norm_mul_self_le x := by
    obtain ⟨a,rfl⟩ := surj A x
    rw [mk_star,← map_mul]
    by_contra! h
    obtain ⟨t,ht,ht'⟩ := exists_between h
    have hpos := (norm_nonneg _).trans ht.le
    have hl : ‖mk A a‖ ≤ Real.sqrt t := by
      apply of_eventual A _ (Real.sqrt_nonneg _)
      filter_upwards [eventual_bound A _ ht] with i hi
      change ‖star (a i)*a i‖ < t at hi
      rw [CStarRing.norm_star_mul_self] at hi
      exact Real.le_sqrt_of_sq_le (by nlinarith)
    nlinarith [Real.sq_sqrt hpos,norm_nonneg (mk A a)]

instance cstarQ : CStarAlgebra (Q A) where

instance nontrivialQ : Nontrivial (Q A) := by
  have h : mk A 1 ≠ mk A 0 := by
    intro he
    have hh := (eq_iff A 1 0).mp he
    change Tendsto (fun i => ‖(1:A i)-0‖) atTop (𝓝 0) at hh
    simp only [sub_zero,norm_one] at hh
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hh)
  exact ⟨_,_,h⟩

end SynchronousBinary.Tsirelson.Rigid.Reduction
