import SynchronousBinary.Six.Analysis.SixPaddedWeights
import SynchronousBinary.Six.Analysis.SixEffectHull

/-! Eliminating the uncharged outcomes. First fix their number and send their
sites to infinity. Only then split the missing mass into arbitrarily many equal
pieces. The resulting comparison is attained on a fixed finite-dimensional
compact set, independent of the number of extra outcomes. -/
noncomputable section
namespace SynchronousBinary.Six
open MatrixAnalysis Filter Set
open scoped Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {I J V : Type*} [Fintype I] [Fintype J]

structure SubEffects (I V : Type*) [Fintype I] [Ring V] [StarRing V] [PartialOrder V] where
  effect : I → V
  cover : I → V
  positive : ∀ i, 0 ≤ effect i
  subunital : (∑ i, effect i) ≤ 1
  projection : ∀ i, IsStarProjection (cover i)
  fixes : ∀ i, cover i*effect i = effect i

/-- Score after removal of the free filler, in terms of base moments alone. -/
def relaxedScore [DecidableEq I] (w : Moments I) (l c : I → ℝ) (v : EffectData I) : ℝ :=
  1 - (∑ i, v.1 i i) + (∑ i,∑ j,(w i j-offUnit i j)*v.1 i j) +
    (∑ i,l i*v.2.1 i) - ∑ i,c i*v.2.2 i i

private lemma off_sum [DecidableEq I] (v : Moments I) :
    (∑ i,∑ j,offUnit i j*v i j) = (∑ i,∑ j,v i j) - ∑ i,v i i := by
  have E (i j) : offUnit i j*v i j = v i j - (if i=j then v i j else 0) := by by_cases e : i=j <;> simp [offUnit,e]
  simp only [E,Finset.sum_sub_distrib]; simp

variable [Ring V] [StarRing V] [Algebra ℝ V] [PartialOrder V]

private theorem padded_identity [DecidableEq I] [DecidableEq J] (τ : V →ₗ[ℝ] ℝ) (h1 : τ 1 = 1)
    (T : SupportedEffects (I ⊕ J) V) (w : Moments I) (l c : I → ℝ) :
    effectScore τ T (paddedWeight w) (Sum.elim l (fun _ => 0)) (Sum.elim c (fun _ => 0)) =
      relaxedScore w l c (effectData τ (T.effect ∘ Sum.inl) (T.cover ∘ Sum.inl)) -
        ∑ j : J, τ (T.effect (.inr j)*T.effect (.inr j)) := by
  have one : (∑ i,∑ j,τ (T.effect i*T.effect j)) = 1 := by
    simp only [← map_sum, ← Finset.mul_sum, T.total, mul_one, h1]
  unfold effectScore
  simp_rw [paddedWeight, add_mul, Finset.sum_add_distrib]
  rw [off_sum,one]
  simp only [relaxedScore,effectData,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,
    zero_mul,Finset.sum_const_zero,add_zero,(T.projection _).isIdempotentElem.eq]
  ring

private def fill (S : SubEffects I V) {n : ℕ} (hn : 0<n) [StarOrderedRing V] [PosSMulMono ℝ V] : SupportedEffects (I ⊕ Fin n) V where
  effect := Sum.elim S.effect (fun _ => (n:ℝ)⁻¹ • (1-∑ i,S.effect i))
  cover := Sum.elim S.cover (fun _ => 1)
  positive i := by
    rcases i with i|i
    · exact S.positive i
    · exact smul_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹) (sub_nonneg.mpr S.subunital)
  total := by
    rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_smul]
    abel
  projection i := by rcases i with i|i; exact S.projection i; exact IsStarProjection.one _
  fixes i := by rcases i with i|i; exact S.fixes i; exact one_mul _

/-- For every fixed admissible quotient kernel and every subunital POVM one
may compete on the fixed compact moment hull with the full relaxed score. -/
theorem ChargeComparison.relaxed {I : Type} [Fintype I] [DecidableEq I] (h : ChargeComparison)
    (M : FiniteModel) (S : SubEffects I M.algebra.toStarSubalgebra) (a b f l c : I → ℝ)
    (order : OrderedLists a b) (cost : ∀ i, 0 ≤ c i) :
    let τ := realPartTrace M.trace.toLinearMap
    let W := quotientWeight a b f
    ∃ v ∈ effectHull I, relaxedScore W l c (effectData τ S.effect S.cover) ≤ relaxedScore W l c v := by
  let τ := realPartTrace M.trace.toLinearMap
  let W := quotientWeight a b f
  let target := relaxedScore W l c (effectData τ S.effect S.cover)
  let R := 1-∑ i,S.effect i
  have fit (B : ℝ) (lt : B < target) : ∃ v ∈ effectHull I, B < relaxedScore W l c v := by
    have gap : 0 < target-B := sub_pos.mpr lt
    obtain ⟨N, high⟩ := exists_nat_gt (τ (R*R)/(target-B))
    have npos : 0 < N+1 := by omega
    let n := N+1
    have hn : (0:ℝ)<n := Nat.cast_pos.mpr npos
    let T := fill S npos
    have rem : (∑ j : Fin n,τ (T.effect (.inr j)*T.effect (.inr j))) = τ (R*R)/n := by
      change (∑ _ : Fin n, τ (((n:ℝ)⁻¹ • R)*((n:ℝ)⁻¹ • R))) = _
      simp only [smul_mul_assoc,mul_smul_comm,map_smul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,smul_eq_mul]
      field_simp
    have small : τ (R*R)/n < target-B := by
      apply (div_lt_iff₀ hn).mpr
      have E := (div_lt_iff₀ gap).mp high
      dsimp [n]; push_cast; nlinarith only [E,gap]
    have src := padded_identity τ (congrArg Complex.re M.normalized) T W l c
    rw [rem] at src
    obtain ⟨d,hd,E,win⟩ := h.padding (J := Fin n) a b f order (Sum.elim l (fun _ => 0)) (Sum.elim c (fun _ => 0))
      (fun i => by rcases i with i|i; exact cost i; exact le_rfl) ⟨.inr ⟨0,npos⟩, rfl⟩ M T B (by
        rw [src]; change B < target - τ (R*R)/n; linarith)
    let A := E.effect ∘ Sum.inl
    let P := E.cover ∘ Sum.inl
    refine ⟨effectData (mTrace d) A P, subset_closure ⟨d,hd,A,P,(fun i => E.positive _),?_,(fun i => E.projection _),fun i => E.fixes _,rfl⟩,?_⟩
    · intro i; exact E.total ▸ (Finset.single_le_sum (fun j _ => E.positive j) (Finset.mem_univ (Sum.inl i : I ⊕ Fin n)))
    · rw [padded_identity (mTrace d) (mTrace_one hd) E W] at win
      exact win.trans_le (sub_le_self _ (Finset.sum_nonneg fun j _ =>
        matrixTraceReal_nonneg d (E.positive (.inr j)).isSelfAdjoint.mul_self_nonneg))
  obtain ⟨v,hv,best⟩ := (effectHull_compact I).exists_isMaxOn (by obtain ⟨v,hv,_⟩ := fit (target-1) (by linarith); exact ⟨v,hv⟩)
    (f := relaxedScore W l c) (by unfold relaxedScore; fun_prop)
  refine ⟨v,hv,le_of_not_gt (fun lose => ?_)⟩
  obtain ⟨v',hv',better⟩ := fit _ lose
  exact not_lt_of_ge (best hv') better

end SynchronousBinary.Six
