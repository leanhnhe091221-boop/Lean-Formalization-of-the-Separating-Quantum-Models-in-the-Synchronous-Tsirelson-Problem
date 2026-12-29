import SynchronousBinary.Tsirelson.FlowSectionPrimitive
import SynchronousBinary.Tsirelson.ResponseAnalytic
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Ring.Units

/-! Analytic parallel transport along a continuous, small, time-dependent
generator. The implicit equation is posed in the Banach algebra of paths.
For skew generators unitarity follows from the product rule and openness of
the group of units, including in infinite-dimensional algebras. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Flow
open Filter Topology
local notation "I" => unitInterval
set_option maxHeartbeats 700000
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- Solve `g = 1 + L (g * G)` analytically around `G = 0`, with differential `L`. -/
theorem exists_volterra (L : A →L[ℝ] A) :
    ∃ g : A → A, g 0 = 1 ∧ AnalyticAt ℝ g 0 ∧
      (∀ x, fderiv ℝ g 0 x = L x) ∧
      (∀ᶠ G in 𝓝 (0:A), g G = 1 + L (g G * G)) ∧
      (∀ᶠ z in 𝓝 ((0,1):A × A), z.2 = 1 + L (z.2 * z.1) → z.2 = g z.1) := by
  let F := fun z : A × A => z.2 - L ((1 + z.2) * z.1)
  let fst := ContinuousLinearMap.fst ℝ A A
  let snd := ContinuousLinearMap.snd ℝ A A
  have ha : AnalyticAt ℝ F 0 :=
    (snd.analyticAt 0).sub ((L.analyticAt _).comp
      (((analyticAt_const (v := (1:A))).add (snd.analyticAt 0)).mul (fst.analyticAt 0)))
  have hz : F 0 = 0 := by simp [F]
  have hd (x y : A) : fderiv ℝ F 0 (x,y) = y - L x := by
    have dh := snd.hasFDerivAt.sub (L.hasFDerivAt.comp (0:A × A)
      ((snd.hasFDerivAt.const_add 1).mul' fst.hasFDerivAt))
    unfold F
    rw [show fderiv ℝ (fun z : A × A => z.2 - L ((1 + z.2) * z.1)) 0 = _ from dh.fderiv]
    simp [fst, snd]
  obtain ⟨h,h0,hh,dh,he,hu⟩ := implicit_zero F (ContinuousLinearEquiv.refl ℝ A)
    ha hz (by intro x; simp [hd])
  refine ⟨fun G => 1 + h G, by simp [h0], (analyticAt_const (v := (1:A))).add hh, ?_, ?_, ?_⟩
  · intro x
    rw [(hh.hasStrictFDerivAt.hasFDerivAt.const_add 1).fderiv,dh,hd]
    simp
  · filter_upwards [he] with G hG
    exact congrArg ((1:A) + ·) (sub_eq_zero.mp hG)
  · have ht : Tendsto (fun z : A × A => (z.1,z.2 - 1)) (𝓝 (0,1)) (𝓝 (0,0)) := by
      simpa using (continuous_fst.prodMk (continuous_snd.sub continuous_const) :
        Continuous (fun z : A × A => (z.1,z.2 - 1))).tendsto (0,1)
    filter_upwards [ht.eventually hu] with z hz'
    intro eq
    have e : F (z.1,z.2 - 1) = 0 := by
      change z.2 - 1 - L ((1 + (z.2 - 1)) * z.1) = 0
      rw [add_sub_cancel, sub_eq_zero]
      exact sub_eq_iff_eq_add'.mpr eq
    change z.2 = 1 + h z.1
    rw [← show z.2 - 1 = h z.1 from hz' e, add_sub_cancel]

variable [StarRing A] [StarModule ℝ A] [ContinuousStar A]

/-- A solution in the open group of units is unitary if the generator is skew. -/
theorem unitary_of_skew {g G : C(I,A)} (hu : IsUnit g) (h0 : g 0 = 1)
    (h : ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (extend g) (extend g t * extend G t) t)
    (hs : star G = -G) : star g * g = 1 ∧ g * star g = 1 := by
  have dh : ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (extend (g * star g)) 0 t := by
    intro t ht
    have ds : star (extend G t) = -extend G t :=
      ContinuousMap.ext_iff.mp hs (Set.projIcc 0 1 zero_le_one t)
    have d := (h t ht).mul (h t ht).star
    rw [star_mul, ds, neg_mul, mul_neg, mul_assoc, add_neg_cancel] at d
    exact d
  have eq : g * star g = 1 := by
    apply ContinuousMap.ext
    intro t
    rw [apply_eq_of_deriv_zero _ dh t]
    simp [h0]
  refine ⟨hu.mul_left_cancel ?_, eq⟩
  rw [← mul_assoc, eq, one_mul, mul_one]

variable (A) in
/-- Analytic evolution operator used in the homotopy of Lemma 7.2. -/
theorem exists_solution :
    ∃ g : C(I,A) → C(I,A), g 0 = 1 ∧ AnalyticAt ℝ g 0 ∧
      (∀ x, fderiv ℝ g 0 x = J A x) ∧
      ∀ᶠ G in 𝓝 0, g G 0 = 1 ∧
        (∀ t ∈ Set.Ioo (0:ℝ) 1,
          HasDerivAt (extend (g G)) (extend (g G) t * extend G t) t) ∧
        (star G = -G → star (g G) * g G = 1 ∧ g G * star (g G) = 1) := by
  obtain ⟨g,h0,ha,hd,he,_⟩ := exists_volterra (J A)
  refine ⟨g,h0,ha,hd,?_⟩
  have hu : ∀ᶠ G in 𝓝 0, IsUnit (g G) := by
    exact ha.continuousAt.tendsto.eventually
      (Units.isOpen.mem_nhds (show IsUnit (g 0) from h0.symm ▸ isUnit_one))
  filter_upwards [he,hu] with G hG hU
  have h1 : g G 0 = 1 := by
    rw [hG, ContinuousMap.add_apply, ContinuousMap.one_apply, J_zero, add_zero]
  have dh : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      HasDerivAt (extend (g G)) (extend (g G) t * extend G t) t := by
    intro t ht
    nth_rw 1 [hG]
    exact (hasDerivAt_J (g G * G) t ht).const_add 1
  exact ⟨h1, dh, unitary_of_skew hU h1 dh⟩

end SynchronousBinary.Tsirelson.Response.Flow
