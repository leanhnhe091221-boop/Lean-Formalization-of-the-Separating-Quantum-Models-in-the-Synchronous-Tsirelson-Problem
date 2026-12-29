import SynchronousBinary.Tsirelson.SplitAlignment

/-! The bounded parts of the comparison variables have uniformly bounded
second moments.  A parallelogram estimate therefore transfers the small
score to the symmetries, uniformly in the matrix sizes. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Split
open Matrix MatrixAnalysis Filter TracialUltrapower
open Weighted (MQ utrace Atoms)
open scoped Topology ComplexOrder
set_option maxHeartbeats 1000000

variable {ι : Type} [Fintype ι] {M : Matrix ι ι ℝ}

theorem score_parallelogram {A : Type*} [Ring A] [Algebra ℂ A]
    (τ : A →ₗ[ℂ] ℂ) (M : Matrix ι ι ℝ) (X Y : ι → A) :
    score τ M (X+Y) + score τ M (X-Y) = 2 * score τ M X + 2 * score τ M Y := by
  simp only [score,bil,Pi.add_apply,Pi.sub_apply,add_mul,mul_add,sub_mul,mul_sub,
    map_sub,map_add,Complex.add_re,Complex.sub_re,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

/-- Cost of removing the bounded perturbation at each vertex. -/
theorem remove_perturbation {d : ℕ → ℕ} (hd : ∀ k, 0 < d k) (hm : M.PosSemidef)
    {t R L : ℝ} (hp : 0 < t) {Z T D : ι → MQ d}
    (hz : ∀ i, IsSelfAdjoint (Z i)) (hD : ∀ i, IsSelfAdjoint (D i))
    (he : ∀ i, Z i = T i + (t:ℂ) • D i)
    (hb : ∀ i, gram (utrace d hd) (D i) ≤ L^2)
    (hs : score (utrace d hd) M Z / t^2 ≤ R) :
    score (utrace d hd) M T ≤ (2*R + 2*(∑ i, ∑ j, |M i j|)*L^2)*t^2 := by
  have hpos : ∀ a, 0 ≤ gram (utrace d hd) a := matrixUltratrace_gram_nonneg d hd (hyperfilter ℕ)
  have hreal (a) : (utrace d hd (star a)).re = (utrace d hd a).re := by
    change (matrixUltratrace d hd (hyperfilter ℕ) (star a)).re = _
    rw [matrixUltratrace_star]
    rfl
  have hpair (i j) : |(utrace d hd (D i * D j)).re| ≤ L^2 := by
    simpa only [(hD i).star_eq] using mixed_bound hpos hreal (hb i) (hb j)
  have hscore : score (utrace d hd) M D ≤ (∑ i, ∑ j, |M i j|)*L^2 :=
    (le_abs_self _).trans (bil_abs_bound M hpair)
  have hnonneg : 0 ≤ score (utrace d hd) M (Z + (t:ℂ) • D) := by
    apply score_pos hm hpos
    intro i
    apply (hz i).add
    change star ((t:ℂ) • D i) = _
    simp [star_smul,(hD i).star_eq]
  have heq : Z - (t:ℂ) • D = T := by
    funext i
    simp only [Pi.sub_apply,Pi.smul_apply,he,add_sub_cancel_right]
  have hh := score_parallelogram (utrace d hd) M Z ((t:ℂ) • D)
  rw [heq,score_smul] at hh
  linarith only [hh,hnonneg,(div_le_iff₀ (by positivity : 0<t^2)).mp hs,
    mul_le_mul_of_nonneg_left hscore (sq_nonneg t)]

section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem bounded_moments (τ : A →ₚ[ℂ] ℂ) (hu : τ 1 = 1) (X : ι → A) :
    ∃ L : ℝ, 0 < L ∧ ∀ i k, (τ (X i ^ k)).re ≤ L^k := by
  let _ : Nontrivial A :=
    ⟨0,1,fun he => zero_ne_one ((map_zero τ).symm.trans ((congrArg τ he).trans hu))⟩
  refine ⟨‖X‖+1,by positivity,?_⟩
  intro i k
  exact (Complex.re_le_norm _).trans ((norm_trace_le_traceTwoNorm τ hu _).trans
    ((traceTwoNorm_le τ hu _).trans ((norm_pow_le _ _).trans
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm X i).trans
        (le_add_of_nonneg_right zero_le_one)) _))))

omit [StarOrderedRing A] in
theorem decoded_gram {d : ℕ → ℕ} {hd : ∀ k, 0 < d k}
    {τ : A →ₚ[ℂ] ℂ} {X Y : A} {T D : MQ d} {L : ℝ} (hD : IsSelfAdjoint D)
    (hl : ∀ k : ℕ, (utrace d hd ((1+T)*D^k)).re = (τ (X^k)).re ∧
      (utrace d hd ((1-T)*D^k)).re = (τ (Y^k)).re)
    (hx : (τ (X^2)).re ≤ L^2) (hy : (τ (Y^2)).re ≤ L^2) :
    gram (utrace d hd) D ≤ L^2 := by
  obtain ⟨hp,hq⟩ := hl 2
  simp only [add_mul,sub_mul,one_mul,map_add,map_sub,Complex.add_re,Complex.sub_re] at hp hq
  rw [gram,hD.star_eq,← sq]
  linarith

end

end SynchronousBinary.Tsirelson.Split
