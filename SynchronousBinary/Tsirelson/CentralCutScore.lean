import SynchronousBinary.Tsirelson.CentralCutSum
import SynchronousBinary.Tsirelson.CentralCut

/-! Every tracial state has its score bounded by the scores obtained
from central restrictions of a faithful trace. This avoids choosing
measurable fields. It also applies to nonnormal comparison traces. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace SynchronousBinary.Tsirelson.CentralCut
open scoped ComplexOrder CStarAlgebra
open OperatorSupport VonNeumannOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H)
local notation "A" => M.toStarSubalgebra

theorem cut_positive (τ : A →ₚ[ℂ] ℂ) (hf : ∀ a, τ (star a*a) = 0 → a = 0)
    (Z : A) (hz : IsStarProjection Z) (hn : Z ≠ 0) :
    0 < (τ Z).re ∧ τ Z = ((τ Z).re : ℂ) := by
  have h := Complex.nonneg_iff.mp (τ.map_nonneg hz.nonneg)
  have he : τ Z = ((τ Z).re : ℂ) := by apply Complex.ext <;> simp [h.2]
  refine ⟨h.1.lt_of_ne ?_, he⟩
  intro h0
  exact hn (hf Z (by rw [hz.isSelfAdjoint.star_eq,hz.isIdempotentElem.eq,he, ← h0,Complex.ofReal_zero]))

theorem cut_mono (τ : A →ₚ[ℂ] ℂ) (Z : A) (hz : IsStarProjection Z) (hc : ∀ B, Commute Z B)
    {X Y : A} (h : X ≤ Y) : (τ (Z * X)).re ≤ (τ (Z * Y)).re := by
  have h' := star_left_conjugate_le_conjugate h Z
  rw [hz.isSelfAdjoint.star_eq, mul_assoc, mul_assoc, ← (hc X).eq, ← (hc Y).eq,
    ← mul_assoc, ← mul_assoc, hz.isIdempotentElem.eq] at h'
  exact (Complex.le_def.mp (τ.monotone h')).1


/-- Round both halves of a self-adjoint score to sums of projections,
using the same number of mesh points. -/
lemma mesh_score (x : A) (hx : IsSelfAdjoint x) (t : ℝ) (ht : 0 < t) :
    ∃ n : ℕ, 0 < n ∧ ∃ P Q : Fin n → A,
      (∀ i, IsStarProjection (P i)) ∧ (∀ i, IsStarProjection (Q i)) ∧
      x - (3*t) • (1 : A) ≤ t • (∑ i, P i) - t • (∑ i, Q i) ∧
      t • (∑ i, P i) - t • (∑ i, Q i) ≤ x - t • (1 : A) := by
  let y := x - (2*t) • (1 : A)
  have hy : IsSelfAdjoint y := hx.sub ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _))
  obtain ⟨n, hn⟩ := exists_nat_gt (max ‖y⁺‖ ‖y⁻‖ / t)
  have hn' : 0 < n := by
    exact_mod_cast (lt_of_le_of_lt (by positivity : 0 ≤ max ‖y⁺‖ ‖y⁻‖ / t) hn)
  have hb (z : A) (hz : 0 ≤ z) (hle : ‖z‖ ≤ (n:ℝ)*t) :
      z ≤ ((n:ℝ)*t) • (1:A) := by
    refine le_trans ?_ (smul_le_smul_of_nonneg_right hle (zero_le_one : (0:A) ≤ 1))
    simpa only [Algebra.algebraMap_eq_smul_one] using hz.isSelfAdjoint.le_algebraMap_norm_self
  obtain ⟨hp, hq⟩ := max_le_iff.mp ((div_lt_iff₀ ht).mp hn).le
  obtain ⟨P, hP, _, _, hpl, hpu⟩ :=
    Weighted.spectral_mesh M n t ht.le y⁺ (CFC.posPart_nonneg y) (hb _ (CFC.posPart_nonneg y) hp)
  obtain ⟨Q, hQ, _, _, hql, hqu⟩ :=
    Weighted.spectral_mesh M n t ht.le y⁻ (CFC.negPart_nonneg y) (hb _ (CFC.negPart_nonneg y) hq)
  have hl (z : A) : t • support M z ≤ t • (1:A) :=
    smul_le_smul_of_nonneg_left (support_isProjection M z).le_one ht.le
  refine ⟨n, hn', P, Q, hP, hQ, ?_, ?_⟩
  · rw [Finset.smul_sum, Finset.smul_sum]
    refine le_trans ?_ (sub_le_sub hpl (hqu.trans (add_le_add_right (hl _) _)))
    rw [← sub_sub, CFC.posPart_sub_negPart y hy]
    unfold y
    exact le_of_eq (by module)
  · rw [Finset.smul_sum, Finset.smul_sum]
    refine le_trans (sub_le_sub (hpu.trans (add_le_add_right (hl _) _)) hql) ?_
    rw [add_sub_right_comm, CFC.posPart_sub_negPart y hy]
    unfold y
    exact le_of_eq (by module)


theorem score_comparison_sa (τ σ : A →ₚ[ℂ] ℂ) (ht : τ 1 = 1) (hs : σ 1 = 1)
    (htr : ∀ a b, τ (a*b) = τ (b*a)) (hσ : ∀ a b, σ (a*b) = σ (b*a))
    (hf : ∀ a, τ (star a*a) = 0 → a = 0)
    (x : A) (hx : IsSelfAdjoint x)
    (hcut : ∀ Z : A, IsStarProjection Z → (∀ B, Commute Z B) →
      Z ≠ 0 → (τ (Z*x)).re ≤ 0) :
    (σ x).re ≤ 0 := by
  by_contra! hp
  let t := (σ x).re / 4
  have ht' : 0 < t := by unfold t; positivity
  obtain ⟨n, hn, P, Q, hP, hQ, hl, hu⟩ := mesh_score M x hx t ht'
  have hc (Z : A) (hz : IsStarProjection Z) (hzc : ∀ B, Commute Z B) (hne : Z ≠ 0) :
      (τ (Z * ∑ i, P i)).re < (τ (Z * ∑ i, Q i)).re := by
    have h := cut_mono M τ Z hz hzc hu
    simp only [mul_sub,mul_smul_comm,mul_one,map_sub,← Complex.coe_smul,map_smul,
      smul_eq_mul,Complex.sub_re,Complex.re_ofReal_mul] at h
    exact lt_of_mul_lt_mul_left (a:=t) (by
      linarith only [h, hcut Z hz hzc hne, mul_pos ht' (cut_positive M τ hf Z hz hne).1])
      ht'.le
  have h := sum_comparison M τ σ ht hs htr hσ hn P Q hP hQ hc
  have hh : (σ (x - (3*t) • (1 : A))).re ≤ (σ (t • (∑ i, P i) - t • (∑ i, Q i))).re := (Complex.le_def.mp (σ.monotone hl)).1
  simp only [map_sub,← Complex.coe_smul,map_smul,smul_eq_mul,Complex.sub_re,
    Complex.re_ofReal_mul,hs,Complex.one_re] at hh
  have h' := mul_le_mul_of_nonneg_left h ht'.le
  unfold t at hh h'
  linarith only [hp, hh, h']

/-- A self-adjoint order bound tested against all central restrictions
of a faithful trace holds under every tracial state, including singular ones. -/
theorem score_comparison (τ σ : A →ₚ[ℂ] ℂ) (ht : τ 1 = 1) (hs : σ 1 = 1)
    (htr : ∀ a b, τ (a*b) = τ (b*a)) (hσ : ∀ a b, σ (a*b) = σ (b*a))
    (hf : ∀ a, τ (star a*a) = 0 → a = 0)
    (x : A)
    (hcut : ∀ Z : A, IsStarProjection Z → (∀ B, Commute Z B) →
      Z ≠ 0 → (τ (Z*x)).re ≤ 0) :
    (σ x).re ≤ 0 := by
  have hx : IsSelfAdjoint (x + star x) := by
    rw [IsSelfAdjoint, star_add, star_star, add_comm]
  have h : (σ (x + star x)).re ≤ 0 := by
    apply score_comparison_sa M τ σ ht hs htr hσ hf _ hx
    intro Z hz hc hn
    have he : Z * star x = star (Z*x) := by rw [star_mul, hz.isSelfAdjoint.star_eq, (hc _).eq]
    rw [mul_add, he, map_add, map_star, Complex.add_re, Complex.star_def, Complex.conj_re]
    exact add_nonpos (hcut Z hz hc hn) (hcut Z hz hc hn)
  rw [map_add, map_star, Complex.add_re, Complex.star_def, Complex.conj_re] at h
  linarith only [h]

end SynchronousBinary.Tsirelson.CentralCut
