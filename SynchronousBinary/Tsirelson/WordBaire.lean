import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Analysis.Normed.Module.Connected

/-! Generic specialization of countably many analytic functions on a
connected open chart. This includes simultaneous polynomial relations
among their values and algebraic independence of the input coordinates. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Filter Set
open scoped Topology

variable {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Countable J] {U : Set X}

private theorem polynomial_countable (J : Type*) [Countable J] :
    Countable (MvPolynomial J ℚ) :=
  Function.Injective.countable AddMonoidAlgebra.coeff_injective

/-- A countable family of analytic tests admits a common point witnessing
every nonidentity in any prescribed neighborhood. -/
theorem dense_analytic_tests (hU : IsOpen U) (hc : IsPreconnected U)
    (g : J → X → ℝ) (hg : ∀ j, AnalyticOnNhd ℝ (g j) U) :
    ∀ x ∈ U, ∀ ε : ℝ, 0 < ε → ∃ z ∈ U, dist z x < ε ∧
      ∀ j, g j z = 0 → ∀ y ∈ U, g j y = 0 := by
  let A (j : J) : Set U := {z | g j z = 0 → ∀ y ∈ U, g j y = 0}
  have ho (j : J) : IsOpen (A j) := by
    by_cases h : ∀ y ∈ U, g j y = 0
    · have e : A j = univ := eq_univ_of_forall fun _ _ => h
      rw [e]
      exact isOpen_univ
    · have e : A j = {z : U | g j z ≠ 0} := by ext; simp [A,h]
      rw [e]
      exact isOpen_ne_fun (hg j).continuousOn.domRestrict continuous_const
  have hd (j : J) : Dense (A j) := by
    refine Metric.dense_iff.mpr ?_
    intro x r hr
    by_contra he
    have hz : g j =ᶠ[𝓝 (x : X)] 0 := by
      filter_upwards [hU.mem_nhds x.prop, Metric.ball_mem_nhds (x : X) hr] with y hy hd
      by_contra h
      exact he ⟨⟨y,hy⟩,hd,fun h₀ => (h h₀).elim⟩
    have ha := (hg j).eqOn_zero_of_preconnected_of_eventuallyEq_zero hc x.prop hz
    exact he ⟨x,Metric.mem_ball_self hr,fun _ _ hy => ha hy⟩
  let _ : BaireSpace U := hU.baireSpace
  intro x hx ε hε
  obtain ⟨z,hz,ha⟩ := Metric.dense_iff.mp (dense_iInter_of_isOpen ho hd) ⟨x,hx⟩ ε hε
  exact ⟨z,z.prop,hz,mem_iInter.mp ha⟩

/-- All polynomial relations at the chosen specialization persist over the chart. -/
theorem dense_specialization (hU : IsOpen U) (hc : IsPreconnected U) (f : X → J → ℝ)
    (hf : ∀ j, AnalyticOnNhd ℝ (fun x => f x j) U) :
    ∀ x ∈ U, ∀ ε : ℝ, 0 < ε → ∃ z ∈ U, dist z x < ε ∧
      ∀ p : MvPolynomial J ℚ, MvPolynomial.aeval (f z) p = 0 →
        ∀ y ∈ U, MvPolynomial.aeval (f y) p = 0 := by
  let _ := polynomial_countable J
  exact dense_analytic_tests hU hc (fun p x => MvPolynomial.aeval (f x) p)
    (fun p => AnalyticOnNhd.aeval_mvPolynomial hf p)


variable [Fintype I] {V : Set (I → ℝ)}

private theorem analytic_coord (i : I) : AnalyticOnNhd ℝ (fun x : I → ℝ => x i) V :=
  fun x _ => (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).analyticAt x

private theorem independent_of_chart (hV : IsOpen V) {z : I → ℝ} (hz : z ∈ V)
    (ha : ∀ p : MvPolynomial I ℚ, MvPolynomial.aeval z p = 0 →
      ∀ y ∈ V, MvPolynomial.aeval y p = 0) : AlgebraicIndependent ℚ z := by
  apply algebraicIndependent_iff.mpr
  intro p hp
  have han : AnalyticOnNhd ℝ (fun x : I → ℝ => MvPolynomial.aeval x p) univ :=
    AnalyticOnNhd.aeval_mvPolynomial (f := id) analytic_coord p
  have hn : (fun x : I → ℝ => MvPolynomial.aeval x p) =ᶠ[𝓝 z] 0 :=
    (hV.eventually_mem hz).mono (fun y hy => ha p hp y hy)
  have he := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ z) hn
  apply MvPolynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
  apply MvPolynomial.funext
  intro y
  rw [map_zero,map_zero,MvPolynomial.eval_map]
  exact he (mem_univ y)

/-- Generic specialization and algebraic independence can be imposed at
the same point in any nonempty connected open chart. -/
theorem exists_independent_specialization (hU : IsOpen V) (hc : IsPreconnected V)
    (hne : V.Nonempty) (f : (I → ℝ) → J → ℝ)
    (hf : ∀ j, AnalyticOnNhd ℝ (fun x => f x j) V) :
    ∃ z ∈ V, AlgebraicIndependent ℚ z ∧
      ∀ p : MvPolynomial J ℚ, MvPolynomial.aeval (f z) p = 0 →
        ∀ y ∈ V, MvPolynomial.aeval (f y) p = 0 := by
  let _ := polynomial_countable I
  let _ := polynomial_countable J
  let g : MvPolynomial I ℚ ⊕ MvPolynomial J ℚ → (I → ℝ) → ℝ :=
    Sum.elim (fun p x => MvPolynomial.aeval x p) (fun p x => MvPolynomial.aeval (f x) p)
  have hg (i) : AnalyticOnNhd ℝ (g i) V := by
    rcases i with p|p
    · exact AnalyticOnNhd.aeval_mvPolynomial (f := id) analytic_coord p
    · exact AnalyticOnNhd.aeval_mvPolynomial hf p
  obtain ⟨x,hx⟩ := hne
  obtain ⟨z,hz,_,ha⟩ := dense_analytic_tests hU hc g hg x hx 1 one_pos
  exact ⟨z,hz,independent_of_chart hU hz (fun p => ha (.inl p)),fun p => ha (.inr p)⟩

/-- Local scale invariance of the field extends every specialized
polynomial relation to arbitrary scaling of the inverse coordinates. -/
theorem exists_scaled_specialization (hU : IsOpen V) (hc : IsPreconnected V)
    (hne : V.Nonempty) (hpos : ∀ z ∈ V, ∀ i, 0 < z i)
    (w : (I → ℝ) → J → ℝ) (hw : ∀ j, AnalyticOnNhd ℝ (fun z => w z j) V)
    (hs : ∀ z ∈ V, ∀ᶠ t : ℝ in 𝓝 1, w (t • z) = w z) :
    ∃ z ∈ V, AlgebraicIndependent ℚ z ∧
      ∀ p : MvPolynomial (I ⊕ J) ℚ,
        MvPolynomial.aeval (Sum.elim (fun i => (z i)⁻¹) (w z)) p = 0 →
        ∀ y ∈ V, ∀ H : ℝ,
          MvPolynomial.aeval (Sum.elim (fun i => H / y i) (w y)) p = 0 := by
  let f (z : I → ℝ) : I ⊕ J → ℝ := Sum.elim (fun i => (z i)⁻¹) (w z)
  have hf (j) : AnalyticOnNhd ℝ (fun z => f z j) V := by
    rcases j with i|j
    · intro z hz
      exact (analytic_coord i z hz).inv (hpos z hz i).ne'
    · exact hw j
  obtain ⟨z,hz,hi,ha⟩ := exists_independent_specialization hU hc hne f hf
  refine ⟨z,hz,hi,?_⟩
  intro p hp y hy H
  let g (s : ℝ) : I ⊕ J → ℝ := Sum.elim (fun i => s / y i) (w y)
  have hg (j) : AnalyticOnNhd ℝ (fun s => g s j) univ := by
    rcases j with i|j
    · simp only [g,Sum.elim_inl,div_eq_mul_inv]
      exact analyticOnNhd_id.mul analyticOnNhd_const
    · exact analyticOnNhd_const
  have he : Tendsto (fun s : ℝ => s⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using (tendsto_id (x := 𝓝 (1 : ℝ))).inv₀ one_ne_zero
  have hm : ∀ᶠ t : ℝ in 𝓝 1, t • y ∈ V := by
    have ht : Tendsto (fun t : ℝ => t • y) (𝓝 1) (𝓝 y) := by
      have hc' : Continuous (fun t : ℝ => t • y) := continuous_id.smul continuous_const
      simpa only [one_smul] using hc'.tendsto (1 : ℝ)
    exact ht.eventually (hU.eventually_mem hy)
  have hn : (fun s => MvPolynomial.aeval (g s) p) =ᶠ[𝓝 (1 : ℝ)] 0 := by
    filter_upwards [he.eventually hm,he.eventually (hs y hy)] with s hsy hsw
    have eg : g s = f (s⁻¹ • y) := by
      funext j
      rcases j with i|j
      · simp [f,g,div_eq_mul_inv,mul_comm]
      · exact (congrFun hsw j).symm
    rw [eg]
    exact ha p hp _ hsy
  exact (AnalyticOnNhd.aeval_mvPolynomial hg p).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ 1) hn (mem_univ H)

end SynchronousBinary.Tsirelson.Word
