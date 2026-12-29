import SynchronousBinary.Tsirelson.ThresholdShape
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Topology

/-! Lemma 11.4. A differentiation and elimination proof replaces
the Vandermonde determinant. Each differentiation reduces the exponent
by one. A linear combination then removes one of the radicands. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Threshold
open Filter MeasureTheory
open scoped Topology
variable {ι : Type*}

private theorem power_derivative (s : Finset ι) (a b : ι → ℝ) {m e : ℝ}
    (hm : m ≠ 0) (he : e ≠ 0) {U : Set ℝ} (ho : IsOpen U)
    (hp : ∀ x ∈ U, ∀ i ∈ s, 0 < a i + m*x)
    (hz : ∀ x ∈ U, (∑ i ∈ s, b i * (a i + m*x)^e) = 0) :
    ∀ x ∈ U, (∑ i ∈ s, b i * (a i + m*x)^(e-1)) = 0 := by
  intro x hx
  have hd (i : ι) (hi : i ∈ s) : HasDerivAt (fun y : ℝ => b i * (a i + m*y)^e)
      (b i * (m * e * (a i + m*x)^(e-1))) x := by
    have hu : HasDerivAt (fun y => a i + m*y) m x := by
      simpa using ((hasDerivAt_id' x).const_mul m).const_add (a i)
    exact (hu.rpow_const (p := e) (Or.inl (hp x hx i hi).ne')).const_mul _
  have hf := HasDerivAt.fun_sum hd
  have heq : (fun y => ∑ i ∈ s, b i * (a i + m*y)^e) =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact hz y hy
  have h0 := (hf.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_const x (0:ℝ))
  apply (mul_eq_zero.mp (show m*e * (∑ i ∈ s, b i * (a i + m*x)^(e-1)) = 0 from ?_)).resolve_left
    (mul_ne_zero hm he)
  rw [Finset.mul_sum, ← h0]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- No nontrivial linear combination of distinct positive affine
radicands raised to half-integral powers can vanish on an open interval. -/
theorem power_independence (s : Finset ι) (a : ι → ℝ) (ha : Function.Injective a)
    (b : ι → ℝ) {m : ℝ} (hm : m ≠ 0) {U : Set ℝ} (ho : IsOpen U) (hu : U.Nonempty)
    (hp : ∀ x ∈ U, ∀ i, 0 < a i + m*x) (n : ℕ)
    (hz : ∀ x ∈ U, (∑ i ∈ s, b i * (a i + m*x)^((1/2:ℝ)-n)) = 0) :
    ∀ i ∈ s, b i = 0 := by
  classical
  induction s using Finset.induction_on generalizing b n with
  | empty => simp
  | @insert k s hks ih =>
    have hne : (1/2:ℝ) - n ≠ 0 := by
      cases n with
      | zero => norm_num
      | succ n => rw [Nat.cast_succ]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hder := power_derivative _ _ _ hm hne ho (fun x hx i _ => hp x hx i) hz
    let c := fun i => b i * (a i - a k)
    have red (x : ℝ) (hx : x ∈ U) :
        (∑ i ∈ s, c i * (a i + m*x)^((1/2:ℝ)-((n+1 : ℕ):ℝ))) = 0 := by
      have he : (∑ i ∈ insert k s, c i * (a i + m*x)^((1/2:ℝ)-((n+1 : ℕ):ℝ))) =
          (∑ i ∈ insert k s, b i * (a i + m*x)^((1/2:ℝ)-n)) -
          (a k + m*x) * (∑ i ∈ insert k s, b i * (a i + m*x)^((1/2:ℝ)-n-1)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.cast_succ, ← sub_sub, Real.rpow_sub_one (hp x hx i).ne']
        unfold c
        field_simp [(hp x hx i).ne']
        ring
      rw [hz x hx, hder x hx, mul_zero, sub_zero, Finset.sum_insert hks] at he
      simpa only [c, sub_self, mul_zero, zero_mul, zero_add] using he
    have hc := ih c (n+1) red
    have hrest (i : ι) (hi : i ∈ s) : b i = 0 := by
      have hik : i ≠ k := by rintro rfl; contradiction
      exact (mul_eq_zero.mp (hc i hi)).resolve_right (sub_ne_zero.mpr (ha.ne hik))
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · obtain ⟨x, hx⟩ := hu
      have he := hz x hx
      rw [Finset.sum_insert hks, Finset.sum_eq_zero (fun j hj => by rw [hrest j hj, zero_mul]),
        add_zero] at he
      exact (mul_eq_zero.mp he).resolve_right (Real.rpow_pos_of_pos (hp x hx i) _).ne'
    · exact hrest i hi


private theorem sqrt_analytic_at {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x) (hp : 0 < f x) :
    AnalyticAt ℝ (fun t => Real.sqrt (f t)) x := by
  have ha : AnalyticAt ℝ (fun t => Real.exp (Real.log (f t) * (1/2))) x :=
    ((hf.log hp).mul analyticAt_const).rexp'
  apply ha.congr
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hp)] with t ht
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht]

variable [Fintype ι]

def noRelation (x : ι → ℝ) : Prop :=
  ∀ b : ι → ℤ, b ≠ 0 → (∑ i, (b i:ℝ) * x i) ≠ 0

theorem ae_radicands (a : ι → ℝ) (ha : Function.Injective a) {m : ℝ} (hm : m ≠ 0)
    {U : Set ℝ} (ho : IsOpen U) (hu : U.Nonempty) (hc : IsPreconnected U)
    (hp : ∀ x ∈ U, ∀ i, 0 < a i + m*x) :
    ∀ᵐ x ∂volume.restrict U, noRelation (fun i => Real.sqrt (a i + m*x)) := by
  classical
  unfold noRelation
  rw [ae_all_iff]
  intro b
  by_cases hb : b = 0
  · exact Eventually.of_forall fun _ h => (h hb).elim
  let f : ℝ → ℝ := fun x => ∑ i, (b i:ℝ) * Real.sqrt (a i + m*x)
  have han : AnalyticOnNhd ℝ f U := by
    intro x hx
    exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul
      (sqrt_analytic_at (f := fun y => a i + m*y) (by fun_prop) (hp x hx i))
  rcases han.eqOn_zero_or_eventually_ne_zero_of_preconnected hc with he|he
  · exfalso
    apply hb
    have h := power_independence Finset.univ a ha (fun i => (b i : ℝ)) hm ho hu hp 0
      (fun x hx => by simpa only [f, Nat.cast_zero, sub_zero, Real.sqrt_eq_rpow,
        Pi.zero_apply] using he hx)
    ext i
    simpa only [Pi.zero_apply, Int.cast_eq_zero] using h i (Finset.mem_univ _)
  · have hn : ∀ᵐ x ∂volume.restrict U, f x ≠ 0 := ae_restrict_le_codiscreteWithin ho.measurableSet he
    exact hn.mono fun _ h _ => h

private theorem nontrivial_scaled {a A : ℝ} (ha : 0 < a) (hA : A ≠ 0) (g : ι → ℝ → ℝ)
    (hg : ∀ i, AnalyticOnNhd ℝ (g i) (Set.Ioo (-a) a)) (b : ι → ℤ)
    (hn : (∑ i, (b i:ℝ)) = 0 → (∑ i, (b i:ℝ) * g i 0) ≠ 0) :
    ∀ᵐ k ∂volume.restrict (Set.Ioo (0:ℝ) a),
      (∑ i, (b i:ℝ) * (A/k + g i k)) ≠ 0 := by
  let U := Set.Ioo (-a) a
  have h0 : (0:ℝ) ∈ U := ⟨by linarith, ha⟩
  let G := fun k => ∑ i, (b i:ℝ) * g i k
  let F := fun k => A * (∑ i, (b i:ℝ)) + k * G k
  have hg' : AnalyticOnNhd ℝ G U := by
    intro k hk
    exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (hg i k hk)
  have hf : AnalyticOnNhd ℝ F U := fun k hk => analyticAt_const.add
    (analyticAt_id.mul (hg' k hk))
  rcases hf.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_Ioo with he|he
  · have hsum : (∑ i, (b i:ℝ)) = 0 := by
      have ht : A*(∑ i, (b i:ℝ)) = 0 := by simpa [F] using he h0
      exact (mul_eq_zero.mp ht).resolve_left hA
    have hne : G 0 ≠ 0 := hn hsum
    have hg₀ : ∀ᶠ k in 𝓝[>] (0:ℝ), G k ≠ 0 :=
      ((hg' _ h0).continuousAt.eventually_ne hne).filter_mono nhdsWithin_le_nhds
    have hu₀ : ∀ᶠ k in 𝓝[>] (0:ℝ), k ∈ U := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds h0)
    obtain ⟨k, hk, hu, hp⟩ := (hg₀.and (hu₀.and self_mem_nhdsWithin)).exists
    have hkg : k * G k = 0 := by simpa [F, hsum] using he hu
    exact False.elim ((mul_ne_zero (show 0 < k from hp).ne' hk) hkg)
  · have hne : ∀ᵐ k ∂volume.restrict U, F k ≠ 0 :=
      ae_restrict_le_codiscreteWithin isOpen_Ioo.measurableSet he
    have hsub : Set.Ioo (0:ℝ) a ⊆ U := Set.Ioo_subset_Ioo (by linarith) le_rfl
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hne,
      ae_restrict_mem measurableSet_Ioo] with k hk hk'
    have hk0 : k ≠ 0 := (show 0 < k from hk'.1).ne'
    intro hz
    apply hk
    calc
      F k = k * (∑ i, (b i:ℝ) * (A/k + g i k)) := by
        unfold F G
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        field_simp
      _ = 0 := by rw [hz, mul_zero]


/-- First part of Lemma 11.4. The two nested almost-everywhere quantifiers
only require analyticity in κ for each fixed μ. The strip is chosen with
positive radicands. At κ = 0 this follows from β < 1/32 and λ₀ ∈ [0,4]. -/
theorem phase_independence {a A β : ℝ} (ha : 0 < a) (hA : A ≠ 0) (hb : 0 < β)
    {U : Set ℝ} (ho : IsOpen U) (hu : U.Nonempty) (hc : IsPreconnected U)
    (x : ι → ℝ) (hinj : Function.Injective x) (lam : ι → ℝ → ℝ → ℝ)
    (he : ∀ i μ, μ ∈ U → lam i μ 0 = x i)
    (han : ∀ i μ, μ ∈ U → AnalyticOnNhd ℝ (lam i μ) (Set.Ioo (-a) a))
    (hp : ∀ i μ, μ ∈ U → ∀ k ∈ Set.Ioo (-a) a, 0 < 1-4*β*(lam i μ k-μ)) :
    ∀ᵐ μ ∂volume.restrict U, ∀ᵐ k ∂volume.restrict (Set.Ioo (0:ℝ) a),
      noRelation (fun i => invCurve (A/k) μ β (lam i μ k)) := by
  classical
  let v := fun i => 1 - 4*β*x i
  have hv : Function.Injective v := by
    intro i j hij
    apply hinj
    apply mul_left_cancel₀ (show 4*β ≠ 0 by positivity)
    unfold v at hij
    linarith
  have radicands (μ : ℝ) (hμ : μ ∈ U) (i : ι) : 0 < v i + 4*β*μ := by
    have h := hp i μ hμ 0 ⟨by linarith, ha⟩
    rw [he i μ hμ] at h
    unfold v
    linarith
  filter_upwards [ae_radicands v hv (show 4*β ≠ 0 by positivity) ho hu hc radicands,
    ae_restrict_mem ho.measurableSet] with μ hm hμ
  let g := fun i k => (1 - rad μ β (lam i μ k))/(2*β)
  have hg (i : ι) : AnalyticOnNhd ℝ (g i) (Set.Ioo (-a) a) := by
    intro k hk
    have ht := han i μ hμ k hk
    have hd := sqrt_analytic_at (f := fun t => 1-4*β*(lam i μ t-μ)) (by fun_prop)
      (hp i μ hμ k hk)
    exact (analyticAt_const.sub hd).div_const
  unfold noRelation
  rw [ae_all_iff]
  intro b
  by_cases hb' : b = 0
  · exact Eventually.of_forall fun _ h => (h hb').elim
  have hn (hs : (∑ i, (b i:ℝ)) = 0) : (∑ i, (b i:ℝ) * g i 0) ≠ 0 := by
    intro hz
    apply hm b hb'
    calc
      _ = (∑ i, (b i:ℝ)) - (2*β) * (∑ i, (b i:ℝ) * g i 0) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold g rad v
        dsimp only
        rw [he i μ hμ, show 1 - 4*β*x i + 4*β*μ = 1 - 4*β*(x i-μ) by ring]
        field_simp
        ring
      _ = _ := by rw [hs, hz, mul_zero, sub_self]
  exact (nontrivial_scaled ha hA g hg b hn).mono fun _ h _ => h

end SynchronousBinary.Tsirelson.Threshold
