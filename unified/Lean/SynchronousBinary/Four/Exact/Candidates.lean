import SynchronousBinary.Four.Exact.Maximizer

/-!
# The compact set of possible extreme points

Off the half-marginal slice, the formula (4.9) forces the dimensions
of a convergent sequence to stabilize. Fixed-size realizations form a
compact set, so the limit also has a realization in that size.
-/
noncomputable section
namespace SynchronousBinary.FourExact
open Module LinearMap FourGraded Set

/-- The square of the distance of the four marginals from the center. -/
def deviation (m : Moment) : ℝ := ∑ i, (m i i - 1 / 2)^2

lemma deviation_nonneg (m : Moment) : 0 ≤ deviation m :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma deviation_eq_zero (m : Moment) : deviation m = 0 ↔ ∀ i, m i i = 1 / 2 := by
  rw [deviation, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [sub_eq_zero]

lemma continuous_deviation : Continuous deviation := by
  unfold deviation
  fun_prop

/-- The inverse square root formula (4.9). -/
lemma dimension_formula {m : Moment} {d : ℕ} (he : (d : ℝ)^2 * deviation m = 1) :
    (d : ℝ) = (Real.sqrt (deviation m))⁻¹ := by
  have h := congrArg Real.sqrt he
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg d), Real.sqrt_one] at h
  exact eq_inv_of_mul_eq_one_left h

def candidates : Set Moment :=
  {m | MatrixApproximable m ∧
    (deviation m = 0 ∨ ∃ d : ℕ, 0 < d ∧ RealizedAt d m ∧ (d : ℝ)^2 * deviation m = 1)}

lemma candidate_of_stationary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {P : Fin 4 → End ℂ H} {a : Fin 6 → ℝ}
    (ha : AlgebraicIndependent ℚ a) (hd : 0 < finrank ℂ H)
    (hp : ∀ i, IsStarProjection (P i)) (hi : Irreducible P) (h : Stationary P a) :
    operatorMoments P ∈ candidates := by
  have hr := operatorMoments_matrix P hp
  have hv : 0 < dimC H := by unfold dimC; exact_mod_cast hd
  have he (i) : operatorMoments P i i = dimC (LinearMap.range (P i)) / dimC H := by
    rw [operatorMoments, (hp i).isIdempotentElem.eq, trace_rank (hp i).isIdempotentElem]
  refine ⟨(matrixApproximable_iff_mem_closure _).mpr (subset_closure (hr.matrix hd)), ?_⟩
  rcases rank_alternative ha (fun i => (hp i).isIdempotentElem) hi h with hall | hroot
  · left
    apply (deviation_eq_zero _).mpr
    intro i
    rw [he, hall]; field_simp
  · refine Or.inr ⟨_,hd,hr,?_⟩
    change dimC H ^ 2 * deviation (operatorMoments P) = 1
    rw [deviation, Finset.mul_sum]
    refine Eq.trans ?_ hroot
    apply Finset.sum_congr rfl
    intro i _
    rw [he]
    field_simp

/-- The actual irreducible stationary maximizers used to approximate
extreme points. Each objective attains its maximum at the indicated size. -/
def genericMaxima : Set Moment :=
  {m | ∃ (d : ℕ) (P : Fin 4 → Mat d) (b : Fin 4 → ℝ) (a : Fin 6 → ℝ),
    0 < d ∧ (∀ i, IsStarProjection (P i)) ∧ AlgebraicIndependent ℚ a ∧
    Irreducible (matrixOperator ∘ P) ∧ Stationary (matrixOperator ∘ P) a ∧
    m = matrixMoments P ∧ (∀ q, RealizedAt d q → score b a q ≤ score b a m)}

theorem genericMaxima_subset : genericMaxima ⊆ candidates := by
  rintro _ ⟨d,P,b,a,hd,hp,ha,hi,h,rfl,_⟩
  rw [← matrixOperator_moments]
  exact candidate_of_stationary ha (by rwa [finrank_euclideanSpace_fin])
    (fun i => (hp i).map matrixOperator) hi h

theorem generic_maximum_dominates (b : Fin 4 → ℝ) {a : Fin 6 → ℝ}
    (ha : AlgebraicIndependent ℚ a) {m₀ : Moment} (h₀ : MatrixRealizable m₀) :
    ∃ m ∈ genericMaxima, fourObjective b a m₀ ≤ fourObjective b a m := by
  obtain ⟨d,P,hd,hp,hle,hi,h,hmax,_⟩ := exists_irreducible_maximizer b a h₀
  exact ⟨_,⟨d,P,b,a,hd,hp,ha,hi,h,rfl,hmax⟩,hle⟩

open Filter Topology

/-- The limiting argument in Section 4.3. Away from the half-marginal
slice the integer dimensions converge and hence are eventually constant. -/
theorem dimension_eventually_constant {x : ℕ → Moment} {d : ℕ → ℕ} {m : Moment}
    (hx : Tendsto x atTop (𝓝 m)) (hn : deviation m ≠ 0)
    (he : ∀ k, (d k : ℝ)^2 * deviation (x k) = 1) :
    ∃ n : ℕ, (∀ᶠ k in atTop, d k = n) ∧ (n : ℝ) = (Real.sqrt (deviation m))⁻¹ := by
  have hpos := lt_of_le_of_ne (deviation_nonneg m) (Ne.symm hn)
  have hlim : Tendsto (fun k => (d k : ℝ)) atTop (𝓝 (Real.sqrt (deviation m))⁻¹) := by
    have t := (continuous_deviation.continuousAt.tendsto.comp hx).sqrt.inv₀
      (Real.sqrt_ne_zero'.mpr hpos)
    exact t.congr' (Eventually.of_forall fun k => (dimension_formula (he k)).symm)
  obtain ⟨n,hval⟩ := Nat.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto hlim
    (Eventually.of_forall fun k => Set.mem_range_self (d k))
  rw [← hval] at hlim
  have ht : Tendsto d atTop (𝓝 n) :=
    Nat.isClosedEmbedding_coe_real.isInducing.tendsto_nhds_iff.mpr hlim
  exact ⟨n, ht.eventually (p := fun j => j = n) (by simp [nhds_discrete]), hval⟩

lemma candidates_closed : IsClosed candidates := by
  apply IsSeqClosed.isClosed
  intro x m hx ht
  refine ⟨matrixApproximable_isClosed.isSeqClosed (fun k => (hx k).1) ht, ?_⟩
  by_cases hz : deviation m = 0
  · exact Or.inl hz
  right
  have hdev : Tendsto (fun k => deviation (x k)) atTop (𝓝 (deviation m)) :=
    continuous_deviation.continuousAt.tendsto.comp ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hdev.eventually_ne hz)
  have hr (k : ℕ) := (hx (k + N)).2.resolve_left (hN _ (Nat.le_add_left N k))
  choose d hd hm he using hr
  have htail := ht.comp (tendsto_add_atTop_nat N)
  obtain ⟨n,hn,_⟩ := dimension_eventually_constant (d := d) htail hz he
  obtain ⟨k,hk⟩ := hn.exists
  refine ⟨n, hk ▸ hd k, ?_, ?_⟩
  · exact (realizedAt_compact n).isClosed.mem_of_tendsto htail
      (hn.mono fun j hj => hj ▸ hm j)
  · have hc : IsClosed {y | (n : ℝ)^2 * deviation y = 1} :=
      isClosed_eq (continuous_const.mul continuous_deviation) continuous_const
    exact hc.mem_of_tendsto htail (hn.mono fun j hj => hj ▸ he j)

theorem candidates_compact : IsCompact candidates :=
  matrixApproximable_isCompact.of_isClosed_subset candidates_closed fun _ h => h.1

end SynchronousBinary.FourExact
