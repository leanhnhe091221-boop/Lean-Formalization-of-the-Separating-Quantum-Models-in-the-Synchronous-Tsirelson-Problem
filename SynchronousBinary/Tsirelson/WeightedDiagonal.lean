import SynchronousBinary.Tsirelson.WeightedPower

/-! Matrix-limit feasibility is closed for uniformly bounded laws and
a one-sided cost constraint. Every new variable has an actual matrix lift. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted
open MatrixAnalysis Filter
open scoped Topology
set_option maxHeartbeats 1000000

variable {n : ℕ}

abbrev MQ (d : ℕ → ℕ) := MatrixTracialQuotient d (hyperfilter ℕ : Filter ℕ)
abbrev utrace (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) :=
  matrixUltratraceLinear d hd (hyperfilter ℕ)

abbrev Objective (n : ℕ) := C(Moments (Fin n), ℝ)

def cycleObjective [NeZero n] (w : Fin n → ℝ) : Objective n :=
  ⟨fun m => ∑ i, w i * m i (i+1), by fun_prop⟩

def quadratic (w : Moments (Fin n)) : Objective n :=
  ⟨fun m => ∑ i, ∑ j, w i j * m i j, by fun_prop⟩

def value {A : Type*} [Ring A] [Algebra ℂ A]
    (τ : A →ₗ[ℂ] ℂ) (w : Objective n) (X : Fin n → A) :=
  w (fun i j => (τ (X i * X j)).re)

def Feasible (w : Objective n) (law : Fin n → ℕ → ℝ) (bound : ℝ) : Prop :=
  ∃ (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) (Y : Fin n → MQ d),
    (∀ i, IsSelfAdjoint (Y i)) ∧
    (∀ i (k : ℕ), (utrace d hd ((Y i)^k)).re = law i k) ∧
    value (utrace d hd) w Y ≤ bound

def finiteCost {D : ℕ} (w : Objective n) (Z : Fin n → CMatrix D) :=
  w (fun i j => (normalizedTrace (Z i * Z j)).re)

variable (d : ℕ → ℕ) (hd : ∀ k, 0 < d k)

abbrev quot (d : ℕ → ℕ) := matrixQuotientMk d (hyperfilter ℕ : Filter ℕ)

theorem trace_tendsto (B : BoundedMatrixSequence d) :
    Tendsto (fun l => (normalizedTrace (B.val l)).re) (hyperfilter ℕ : Filter ℕ)
      (𝓝 (utrace d hd (quot d B)).re) :=
  Complex.continuous_re.continuousAt.tendsto.comp
    (matrixSequenceUltratrace_tendsto d hd (hyperfilter ℕ) B)

theorem powers_tendsto (B : BoundedMatrixSequence d) (k : ℕ) :
    Tendsto (fun l => (normalizedTrace ((B.val l)^k)).re) (hyperfilter ℕ : Filter ℕ)
      (𝓝 (utrace d hd ((quot d B)^k)).re) := by
  rw [← map_pow]
  have hp (l : ℕ) : (B ^ k).val l = B.val l ^ k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact congrArg (· * B.val l) ih
  simpa only [hp] using trace_tendsto d hd (B^k)

theorem cost_tendsto (w : Objective n) (B : Fin n → BoundedMatrixSequence d) :
    Tendsto (fun l => finiteCost w (fun i => (B i).val l)) (hyperfilter ℕ : Filter ℕ)
      (𝓝 (value (utrace d hd) w (fun i => quot d (B i)))) := by
  unfold finiteCost value
  apply (w.continuous.tendsto _).comp
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  rw [← map_mul]
  exact trace_tendsto d hd (B i * B j)

theorem finite_trial (w : Objective n) (law : Fin n → ℕ → ℝ) (bound K : ℝ)
    (hK : 0 < K) (hm : ∀ i r, law i (r+r) ≤ K^(r+r))
    (h : Feasible w law bound) (m : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ (D : ℕ) (_ : 0 < D) (Z : Fin n → CMatrix D),
      (∀ i, IsSelfAdjoint (Z i)) ∧ (∀ i, matrixOpNorm (Z i) ≤ K) ∧
      (∀ i (r : ℕ), r ≤ m → |(normalizedTrace ((Z i)^r)).re - law i r| < ε) ∧
      finiteCost w Z < bound + ε := by
  obtain ⟨u, hu, Y, hY, hl, hc⟩ := h
  have hnorm (i : Fin n) : ‖matrixLeftRepresentation u hu (hyperfilter ℕ) (Y i)‖ ≤ K :=
    power_norm u hu _ (hY i) _ hK fun r => (hl i _).trans_le (hm i r)
  choose B hB hbk hq using fun i => exists_matrixSelfAdjointRepresentative_bounded
    u hu (hyperfilter ℕ) (Y i) (hY i) K hK.le (hnorm i)
  have eq (i : Fin n) : quot u (B i) = Y i := hq i
  have hp (i : Fin n) (r : Fin (m+1)) :
      ∀ᶠ l in (hyperfilter ℕ : Filter ℕ),
        |(normalizedTrace (((B i).val l)^r.val)).re - law i r.val| < ε := by
    have ht := powers_tendsto u hu (B i) r.val
    rw [eq, hl] at ht
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp ht ε he
  have hct := cost_tendsto u hu w B
  simp only [eq] at hct
  obtain ⟨l, hll, hcl⟩ := ((eventually_all.mpr fun i => eventually_all.mpr (hp i)).and
    (hct.eventually (gt_mem_nhds (hc.trans_lt (lt_add_of_pos_right _ he))))).exists
  refine ⟨u l, hu l, fun i => (B i).val l, ?_, fun i => hbk i l,
    fun i r hr => hll i ⟨r, Nat.lt_succ_of_le hr⟩, hcl⟩
  intro i
  exact congrArg (fun b : BoundedMatrixSequence u => b.val l) (hB i).star_eq


/-- Select increasingly accurate coordinates on longer and longer moment
lists and pass to a single matrix limit. The cost only has an upper bound,
so its coordinate values need not converge along the ordinary sequence. -/
theorem diagonal (w : Objective n) (K : ℝ) (hK : 0 < K)
    (L : ℕ → Fin n → ℕ → ℝ) (c : ℕ → ℝ) (law : Fin n → ℕ → ℝ) (bound : ℝ)
    (hm : ∀ m i r, L m i (r+r) ≤ K^(r+r))
    (hf : ∀ m, Feasible w (L m) (c m))
    (hl : ∀ i r, Tendsto (fun m => L m i r) atTop (𝓝 (law i r)))
    (hc : Tendsto c atTop (𝓝 bound)) : Feasible w law bound := by
  let ε (m : ℕ) := 1/((m:ℝ)+1)
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose D hD Z hZ hKZ hp hcost using fun m =>
    finite_trial w (L m) (c m) K hK (hm m) (hf m) m (ε m) (by unfold ε; positivity)
  let B (i : Fin n) : BoundedMatrixSequence D :=
    ⟨fun m => Z m i, K, hK.le, fun m => hKZ m i⟩
  refine ⟨D,hD,fun i => quot D (B i),?_,?_,?_⟩
  · intro i
    have hb : IsSelfAdjoint (B i) :=
      Subtype.ext (funext fun m => (hZ m i).star_eq)
    exact hb.map (matrixQuotientStarAlgHom D (hyperfilter ℕ : Filter ℕ))
  · intro i r
    apply tendsto_nhds_unique (powers_tendsto D hD (B i) r)
    apply Filter.Tendsto.mono_left _ Nat.hyperfilter_le_atTop
    apply (hl i r).congr_dist
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ he
    filter_upwards [eventually_ge_atTop r] with m hm
    rw [Real.dist_eq, abs_sub_comm]
    exact (hp m i r hm).le
  · have hc' := hc.add he
    rw [add_zero] at hc'
    exact le_of_tendsto_of_tendsto' (cost_tendsto D hD w B)
      (hc'.mono_left Nat.hyperfilter_le_atTop) (fun m => (hcost m).le)

end SynchronousBinary.Tsirelson.Weighted
