import SynchronousBinary.Six.Analysis.SixPartitionScores
import SynchronousBinary.Eight.Clocks.ClockCommonNegativePart

/-! Moving finitely many uncharged outcomes to infinity. Uniformity here comes
from positivity and total mass one of the pair-moment array of *every* POVM, not
from holding a maximizing matrix tuple fixed as the positions move. -/
noncomputable section
namespace SynchronousBinary.Six
open MatrixAnalysis Filter Set
open scoped Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {I J V : Type*} [Fintype I]

def offUnit [DecidableEq I] (i j : I) : ℝ := if i=j then 0 else 1

def paddedWeight [DecidableEq I] [DecidableEq J] (w : Moments I) : Moments (I ⊕ J) :=
  fun k l => offUnit k l + match k,l with
    | .inl i, .inl j => w i j - offUnit i j
    | _, _ => 0

private lemma cross_limit (a b f u : ℝ) : Tendsto (fun e : ℝ => (f-(e⁻¹+u))^2/((a-(e⁻¹+u))*(b-(e⁻¹+u))))
    (𝓝[>] 0) (𝓝 1) := by
  let F (e : ℝ) := (1+e*(u-f))^2/((1+e*(u-a))*(1+e*(u-b)))
  have ct : ContinuousAt F 0 := by unfold F; fun_prop (disch := norm_num)
  have eq0 : F 0 = 1 := by simp [F]
  rw [← eq0]
  apply (ct.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with e he
  have nz : e ≠ 0 := ne_of_gt he
  have mul1 (c : ℝ) : 1+e*(u-c) = -e*(c-(e⁻¹+u)) := by field_simp; ring
  simp only [F, mul1, mul_pow, mul_mul_mul_comm (-e) _ (-e), ← sq]
  rw [mul_div_mul_left _ _ (pow_ne_zero 2 (neg_ne_zero.mpr nz))]

/-- The padded weights are limits of *admissibly ordered* quotient weights. -/
theorem exists_padded_quotient [DecidableEq I] [Fintype J] [DecidableEq J] (a b f : I → ℝ) (h : OrderedLists a b)
    (ε : ℝ) (hε : 0 < ε) : ∃ A B F : I ⊕ J → ℝ, OrderedLists A B ∧ ∀ i j,
      |quotientWeight A B F i j - paddedWeight (J := J) (quotientWeight a b f) i j| < ε := by
  let v (j : J) : ℝ := (Fintype.equivFin J j).val
  have inj : Function.Injective v := fun i j hij => (Fintype.equivFin J).injective (Fin.ext (Nat.cast_injective (R := ℝ) hij))
  let L (e : ℝ) (j : J) := e⁻¹+v j
  have large (c : ℝ) (j : J) : ∀ᶠ e in 𝓝[>] (0:ℝ), c < L e j := by
    exact (tendsto_inv_nhdsGT_zero.eventually (eventually_gt_atTop (c-v j))).mono (fun e he => by dsimp [L]; linarith)
  have order : ∀ᶠ e in 𝓝[>] (0:ℝ), OrderedLists (Sum.elim a (L e)) (Sum.elim b (L e)) := by
    apply Filter.eventually_all.mpr; intro i; apply Filter.eventually_all.mpr; intro j
    cases i with
    | inl i => cases j with
      | inl j => exact .of_forall fun _ ne => h _ _ (fun e => ne (congrArg Sum.inl e))
      | inr j => filter_upwards [large (a i) j, large (b i) j] with e ha hb; exact fun _ => mul_pos_of_neg_of_neg (sub_neg.mpr ha) (sub_neg.mpr hb)
    | inr i => cases j with
      | inl j => filter_upwards [large (a j) i, large (b j) i] with e ha hb; exact fun _ => mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)
      | inr j => refine .of_forall fun e ne => ?_
                 exact mul_self_pos.mpr (sub_ne_zero.mpr fun eq => ne (congrArg Sum.inr (inj (add_left_cancel eq))))
  have lim (i j : I ⊕ J) : Tendsto (fun e => quotientWeight (Sum.elim a (L e)) (Sum.elim b (L e)) (Sum.elim f (L e)) i j)
      (𝓝[>] (0:ℝ)) (𝓝 (paddedWeight (J := J) (quotientWeight a b f) i j)) := by
    cases i with
    | inl i => cases j with
      | inl j => simp [quotientWeight, paddedWeight, offUnit]
      | inr j => simpa [paddedWeight, offUnit, quotientWeight, L] using cross_limit (a i) (b i) (f i) (v j)
    | inr i => cases j with
      | inl j =>
        have eq (e : ℝ) : (L e i - f j)^2 / ((L e i-a j)*(L e i-b j)) =
            (f j-L e i)^2 / ((a j-L e i)*(b j-L e i)) := by rw [← neg_sub (f j), ← neg_sub (a j), ← neg_sub (b j), neg_sq, neg_mul_neg]
        simpa only [paddedWeight, offUnit, quotientWeight, Sum.elim_inr, Sum.elim_inl, Sum.inr_ne_inl,
          if_false, add_zero, eq, L] using cross_limit (a j) (b j) (f j) (v i)
      | inr j =>
        by_cases eq : i=j
        · subst j; simp [paddedWeight, offUnit, quotientWeight]
        · have hn : v i-v j ≠ 0 := sub_ne_zero.mpr (inj.ne eq)
          simp [paddedWeight, offUnit, quotientWeight, L, ← sq, eq, hn]
  have two (i j) := Metric.tendsto_nhds.mp (lim i j) ε hε
  obtain ⟨e, he, hw⟩ := (order.and (Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (two i))).exists
  exact ⟨_,_,_,he,hw⟩

variable [Ring V] [StarRing V] [Algebra ℝ V] [PartialOrder V]

omit [StarRing V] [PartialOrder V] in
private lemma sum_pairs (τ : V →ₗ[ℝ] ℝ) (T : I → V) :
    ∑ i,∑ j, τ (T i*T j) = τ ((∑ i,T i)*(∑ i,T i)) := by rw [Finset.sum_mul]; simp only [Finset.mul_sum,map_sum]

omit [StarRing V] [PartialOrder V] in
lemma effect_weight_error (τ : V →ₗ[ℝ] ℝ) (T : I → V) (h1 : τ 1 = 1) (ht : ∑ i,T i = 1)
    (pos : ∀ i j, 0 ≤ τ (T i*T j)) {w w' : Moments I} {ε : ℝ} (hw : ∀ i j, |w i j-w' i j| ≤ ε) :
    |(∑ i,∑ j,w i j*τ (T i*T j)) - ∑ i,∑ j,w' i j*τ (T i*T j)| ≤ ε := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← sub_mul]
  calc _ ≤ ∑ i,∑ j, |(w i j-w' i j)*τ (T i*T j)| :=
           (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs ..)
       _ ≤ ∑ i,∑ j, ε*τ (T i*T j) := by
         gcongr with i _ j _
         rw [abs_mul, abs_of_nonneg (pos _ _)]; exact mul_le_mul_of_nonneg_right (hw _ _) (pos _ _)
       _ = ε := by simp only [← Finset.mul_sum, sum_pairs, ht, mul_one, h1]

/-- Transfer the ideal padded score to actual matrices at every strict threshold. -/
theorem ChargeComparison.padding {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (h : ChargeComparison) (a b f : I → ℝ) (ord : OrderedLists a b) (l c : I ⊕ J → ℝ)
    (cost : ∀ i, 0 ≤ c i) (free : ∃ i, c i = 0) (M : FiniteModel) (T : SupportedEffects (I ⊕ J) M.algebra.toStarSubalgebra)
    (B : ℝ) (hB : B < effectScore (realPartTrace M.trace.toLinearMap) T (paddedWeight (quotientWeight a b f)) l c) :
    ∃ (d : ℕ), 0 < d ∧ ∃ E : SupportedEffects (I ⊕ J) (CMatrix d), B < effectScore (mTrace d) E (paddedWeight (quotientWeight a b f)) l c := by
  let W := paddedWeight (J := J) (quotientWeight a b f)
  let τ := realPartTrace M.trace.toLinearMap
  let gap := effectScore τ T W l c - B
  have hg : 0 < gap := sub_pos.mpr hB
  obtain ⟨a',b',f',ord',near⟩ := exists_padded_quotient (J := J) a b f ord (gap/3) (by positivity)
  let W' := quotientWeight a' b' f'
  have close' {V : Type} [Ring V] [StarRing V] [Algebra ℝ V] [PartialOrder V]
      (σ : V →ₗ[ℝ] ℝ) (E : SupportedEffects (I ⊕ J) V) (h1 : σ 1=1) (pos : ∀ i j, 0 ≤ σ (E.effect i*E.effect j)) :
      |effectScore σ E W' l c-effectScore σ E W l c| ≤ gap/3 := by
    simpa only [effectScore,sub_sub_sub_cancel_right,add_sub_add_right_eq_sub] using
      effect_weight_error σ E.effect h1 E.total pos (fun i j => (near i j).le)
  have e₀ := close' τ T (congrArg Complex.re M.normalized) (fun i j =>
    (Complex.nonneg_iff.mp (ProjectionDifference.trace_positive_product M.trace M.cyclic _ _ (T.positive i) (T.positive j))).1)
  obtain ⟨d, hd, E, e₁⟩ := h _ a' b' f' ord' l c cost free M T (B+gap/2) (by
    change B+gap/2 < effectScore τ T W' l c
    have hbase : gap = effectScore τ T W l c - B := rfl
    linarith [(abs_le.mp e₀).1])
  have e₂ := close' (mTrace d) E (mTrace_one hd) (fun i j => by rw [mTrace_norm]; exact
    (Complex.nonneg_iff.mp (normalizedTrace_mul_nonneg _ _ (E.positive i) (E.positive j))).1)
  refine ⟨d,hd,E,?_⟩
  change B < effectScore (mTrace d) E W l c
  change B+gap/2 < effectScore (mTrace d) E W' l c at e₁
  linarith [(abs_le.mp e₂).2]

end SynchronousBinary.Six
