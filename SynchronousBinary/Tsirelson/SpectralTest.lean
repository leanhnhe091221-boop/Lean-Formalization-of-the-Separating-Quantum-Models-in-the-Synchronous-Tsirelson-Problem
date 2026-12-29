import SynchronousBinary.Tsirelson.Reduction
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! §18.2. A polynomial test for the law of the sum, with the four
linear coefficients chosen as in the change of variables to symmetries.
This step is independent of the word construction. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band
open MeasureTheory Filter
open scoped ComplexOrder
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def realTest (p : Polynomial ℝ) (a : ℝ) (K : Moments (Fin 4)) (z : System) : ℝ :=
  (∫ x, p.eval (x:ℝ) ∂law z) + a * cost K (cancelField K) z

theorem approximate_integral (f : ℝ → ℝ) (hf : Continuous f)
    (p : Polynomial ℝ) {ε : ℝ} (hp : ∀ x ∈ Set.Icc (0:ℝ) 4, |p.eval x - f x| < ε)
    (z : System) :
    |(∫ x, p.eval (x:ℝ) ∂law z) - ∫ x, f (x:ℝ) ∂law z| ≤ ε := by
  have h₁ : Integrable (fun x : Interval => p.eval (x:ℝ)) (law z) :=
    (p.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₂ : Integrable (fun x : Interval => f (x:ℝ)) (law z) :=
    (hf.comp continuous_subtype_val).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_sub h₁ h₂, ← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le_const (μ:=law z)
    (f:=fun x : Interval => p.eval (x:ℝ) - f x) (C:=ε)
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact (hp _ x.property).le)
  simpa using h

theorem real_polynomial_gap {K : Moments (Fin 4)} (hn : ¬ ReflectionTransfer K) :
    ∃ (t : System) (p : Polynomial ℝ) (a ε : ℝ), 0 < ε ∧
      ∀ w ∈ matrixLimits, realTest p a K t + ε < realTest p a K w := by
  classical
  unfold ReflectionTransfer at hn
  obtain ⟨t,ht⟩ := not_forall.mp hn
  let score := cost K (cancelField K)
  have hout : (calls (law t),score t) ∉ graph law score matrixLimits := by
    rintro ⟨w,hw,he⟩
    have hL : law w = law t := calls_injective (congrArg Prod.fst he)
    have hq : score w = score t := congrArg Prod.snd he
    apply ht
    refine ⟨w,hw,hL,fun k => ?_,?_⟩
    · rw [reflection_moments,reflection_moments,hL]
    · rw [reflection_cost,reflection_cost]
      exact le_of_eq (congrArg (fun x => 2*x + (∑ i, ∑ j, K i j)/2) hq)
  have hgraph := graph_compact_convex K (cancelField K)
  obtain ⟨F,u,hsmall,hbig⟩ :=
    geometric_hahn_banach_point_closed hgraph.2 hgraph.1.isClosed hout
  let a := F (0,1)
  let ℓ := F.comp (ContinuousLinearMap.inl ℝ (Interval → ℝ) ℝ)
  obtain ⟨s,r,hr⟩ := finite_tests ℓ
  let f := fun x : ℝ => ∑ i ∈ s, r i * max (x - i) 0
  have hf : Continuous f := by unfold f; fun_prop
  have he (z : System) : F (calls (law z),score z) =
      (∫ x, f (x:ℝ) ∂law z) + a * score z := by
    have hi (i : Interval) (_ : i ∈ s) :
        Integrable (fun x : Interval => r i * max ((x:ℝ)-i) 0) (law z) :=
      (continuous_const.mul (hinge_continuous i)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    unfold f
    rw [integral_finsetSum s hi]
    simp only [integral_const_mul]
    change F _ = (∑ i ∈ s, r i * calls (law z) i) + a * score z
    rw [← hr]
    change F _ = F (calls (law z),0) + F (0,1) * score z
    rw [mul_comm,← smul_eq_mul,← map_smul,← map_add]
    simp
  let ε := (u - F (calls (law t),score t))/4
  have hε : 0 < ε := div_pos (sub_pos.mpr hsmall) (by norm_num)
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 4 f hf.continuousOn ε hε
  have hbound (z : System) : |realTest p a K z - F (calls (law z),score z)| ≤ ε := by
    rw [he,realTest]
    unfold score
    rw [add_sub_add_right_eq_sub]
    exact approximate_integral f hf p hp z
  refine ⟨t,p,a,ε,hε,fun w hw => ?_⟩
  have hh := hbig (calls (law w),score w) ⟨w,hw,rfl⟩
  have heps : 4*ε = u - F (calls (law t),score t) := by unfold ε; ring
  linarith only [heps, hε, hh, (abs_le.mp (hbound t)).2,(abs_le.mp (hbound w)).1]

theorem spectral_gap_of_variation {K : Moments (Fin 4)} (hc : CentralEnclosure K)
    (hv : ClusterVariation K) (hs : PentagonSplitting) :
    ∃ (t : System) (p : Polynomial ℝ) (a ε : ℝ), 0 < ε ∧
      ∀ w ∈ matrixLimits, realTest p a K t + ε < realTest p a K w := by
  apply real_polynomial_gap
  intro ht
  obtain ⟨u,hu,hmono,hpoly,hn,hsgn⟩ := AppendixB.finite_sign_test (upperSix K) hc
  obtain ⟨M,sym,hd,h⟩ := hv u hu hmono hpoly hn ht
  apply not_cycle_of_splitting hs
  refine cycle_of_clusters M sym ?_ h
  intro i
  rw [hd]
  exact lt_trans (hsgn i).1 (by norm_num)

end SynchronousBinary.Tsirelson.Band
