import SynchronousBinary.Tsirelson.RecoveryFirst
import SynchronousBinary.Tsirelson.RecoveryLaws
import SynchronousBinary.Tsirelson.SplitTransfer
import SynchronousBinary.MatrixUltraproductCornerPOVM

/-! Applying Theorem 5.1 to the two spectral perturbations in (6.2). -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Recovery
open Filter MatrixAnalysis Split
open scoped ComplexOrder
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ}
namespace Trial

def input (S : Trial (Index m)) (δ t : ℝ) : Fin 5 → S.alg :=
  ![S.G, S.spec (location 1), S.spec (location δ),
    S.spec (location 1) + t • S.G, S.spec (location δ) - t • S.G]

theorem input_sa (S : Trial (Index m)) (δ t : ℝ) (i : Fin 5) :
    IsSelfAdjoint (S.input δ t i) := by
  have hg := IsSelfAdjoint.smul (show IsSelfAdjoint t from star_trivial t) S.proj.isSelfAdjoint
  fin_cases i
  · exact S.proj.isSelfAdjoint
  · exact S.spec_sa _
  · exact S.spec_sa _
  · exact (S.spec_sa _).add hg
  · exact (S.spec_sa _).sub hg

theorem spec_pair (S : Trial (Index m)) (a b : Index m → ℝ) :
    (S.τ (S.spec a * S.spec b)).re = ∑ i, a i * b i * (S.τ (S.P i)).re := by
  unfold spec
  rw [trace_spectralSum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single_of_mem i hi]
  · rw [(S.hp i).isIdempotentElem.eq]
  · intro j _ hj
    rw [S.orth i j hj.symm,map_zero,Complex.zero_re,mul_zero]

theorem input_score (S : Trial (Index m)) (δ t : ℝ) :
    PairScore S.τ.toLinearMap t (S.input δ t) = -(2*(Cycle.φ⁻¹)^3) *
      (∑ i, location 1 i * location δ i * (S.τ (S.P i)).re) := by
  let X := S.spec (location 1)
  let Y := S.spec (location δ)
  change (S.τ ((X + t • S.G - X - (t : ℂ) • S.G)^2)).re +
      (S.τ ((Y - t • S.G - Y + (t : ℂ) • S.G)^2)).re -
      2*(Cycle.φ⁻¹)^3*(S.τ (X*Y)).re = _
  rw [Complex.coe_smul,show X + t • S.G - X - t • S.G = 0 by abel,
    show Y - t • S.G - Y + t • S.G = 0 by abel]
  simp [X,Y,S.spec_pair,neg_mul]

end Trial

variable {B : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

def CornerTest (σ : B →ₚ[ℂ] ℂ) (I : Type) [Fintype I] : Prop :=
  ∀ (G : B), IsStarProjection G → 0 < (σ G).re →
    ∀ P : I → B, (∀ u, IsStarProjection (P u)) → (∑ u, P u) = 1 →
      MatrixPOVMApproximable (fun u v => (σ (P u * G * P v * G)).re / (σ G).re)

/-- Equality of the five individual laws and comparison of (5.1) force
simultaneous realizations of both perturbations in the same corner. -/
theorem matches_of_score (S : Trial (Index m)) {δ t : ℝ} (hp : 0 < δ) (hl : δ ≤ 1)
    (σ : B →ₚ[ℂ] ℂ) (hn : σ 1 = 1) (ht : ∀ a b, σ (a*b) = σ (b*a))
    (hf : ∀ a, σ (star a*a) = 0 → a = 0) (hc : CornerTest σ (Index m))
    (Y : Fin 5 → B) (hy : ∀ i, IsSelfAdjoint (Y i))
    (he : ∀ i, SameLaw S.τ σ (S.input δ t i) (Y i))
    (hs : PairScore σ.toLinearMap t Y ≤ PairScore S.τ.toLinearMap t (S.input δ t)) :
    ∃ T, Matches S T δ t := by
  have hG := (he 0).projection hf S.proj (hy 0)
  have hg : (σ (Y 0)).re = S.weight := by simpa only [pow_one] using! he 0 1
  have hpos : 0 < (σ (Y 0)).re := hg.symm ▸ S.pos
  have ha : SameLaw S.τ σ (spectralSum (location 1) S.P) (Y 1) := he 1
  have hb : SameLaw S.τ σ (spectralSum (location δ) S.P) (Y 2) := he 2
  obtain ⟨P,hP,sp,op,mp,ep⟩ := ha.spectral hf (hy 1)
    (location_injective zero_lt_one le_rfl) S.hp S.sum S.orth
  obtain ⟨Q,hQ,sq',_,mq,eq⟩ := hb.spectral hf (hy 2)
    (location_injective hp hl) S.hp S.sum S.orth
  have hφ : 0 < 2*(Cycle.φ⁻¹)^3 := by
    have h : 0 < Cycle.φ := by linarith [Cycle.φ_large]
    positivity
  have step := perturbations_of_score σ ht hf offset_mono offset_pos offset_le hp hl
    P Q hP hQ sp sq' (fun u => (mp u).trans (mq u).symm) (Y 0) (Y 3) (Y 4) t hφ
  change (σ (star (Y 3 - (spectralSum (location 1) P + (t:ℂ) • Y 0)) *
      (Y 3 - (spectralSum (location 1) P + (t:ℂ) • Y 0)))).re +
      (σ (star (Y 4 - (spectralSum (location δ) Q - (t:ℂ) • Y 0)) *
      (Y 4 - (spectralSum (location δ) Q - (t:ℂ) • Y 0)))).re -
      2*(Cycle.φ⁻¹)^3*(σ (spectralSum (location 1) P * spectralSum (location δ) Q)).re ≤
      -(2*(Cycle.φ⁻¹)^3)*(∑ u, location 1 u * location δ u * (σ (P u)).re) →
      P = Q ∧ Y 3 = spectralSum (location 1) P + (t:ℂ) • Y 0 ∧
      Y 4 = spectralSum (location δ) Q - (t:ℂ) • Y 0 at step
  have htg := IsSelfAdjoint.smul (show IsSelfAdjoint t from star_trivial t) (hy 0)
  rw [← ep,← eq,Complex.coe_smul, ((hy 3).sub ((hy 1).add htg)).star_eq,
    ((hy 4).sub ((hy 2).sub htg)).star_eq, sub_add_eq_sub_sub, sub_sub_eq_add_sub] at step
  rw [S.input_score] at hs
  have hcst : Y 4 + t • Y 0 - Y 2 = Y 4 - Y 2 + t • Y 0 := by abel
  simp only [mp,hcst] at step
  obtain ⟨e,e₁,e₂⟩ := step (by simpa only [PairScore,Complex.coe_smul,sq] using! hs)
  subst Q
  let T : Trial (Index m) := ⟨B,σ,hn,ht,
    Y 0,hG,hpos,P,hP,sp,op⟩
  refine ⟨T,hc _ hG hpos _ hP sp,hg,?_,?_⟩
  · intro k
    change ((σ ((spectralSum (location 1) P + t • Y 0)^(k+1))).re -
      (σ ((spectralSum (location 1) P)^(k+1))).re) / ((k:ℝ)+1) = _
    rw [← ep,← e₁, he 3 (k+1), he 1 (k+1)]
    rfl
  · intro k
    change ((σ ((spectralSum (location δ) P + (-t) • Y 0)^(k+1))).re -
      (σ ((spectralSum (location δ) P)^(k+1))).re) / ((k:ℝ)+1) = _
    rw [← eq,neg_smul,← sub_eq_add_neg,← e₂,he 4 (k+1), he 2 (k+1)]
    unfold Trial.increment
    rw [neg_smul,← sub_eq_add_neg]
    rfl

theorem matrix_corner_test (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
    {I : Type} [Fintype I] [Nonempty I] :
    CornerTest (matrixFinitePositiveTrace d hd (hyperfilter ℕ)) I := by
  let τ := matrixFiniteTrace d hd (hyperfilter ℕ)
  intro G hG hg P hP hsum
  have hne : G ≠ 0 := by
    intro e
    simp [e] at hg
  let R i := G * P i * G
  have hp (i) : 0 ≤ R i := hG.isSelfAdjoint.conjugate_nonneg (hP i).nonneg
  have hs : ∑ i, R i = G := by
    simp only [R,← Finset.sum_mul,← Finset.mul_sum,hsum,mul_one,hG.isIdempotentElem.eq]
  have hr (i) : G * R i * G = R i := by
    unfold R
    rw [← mul_assoc,← mul_assoc,hG.isIdempotentElem.eq,mul_assoc,hG.isIdempotentElem.eq]
  have h := matrixFinite_corner_povm_moments_approximable d hd (hyperfilter ℕ)
    Nat.hyperfilter_le_atTop G hG hne R hp hs hr
  convert h using 1
  funext i j
  change (τ (P i * G * P j * G)).re / (τ G).re =
    (τ (R i * R j)).re / (τ G).re
  have e : R i * R j = G * (P i * G * P j * G) := by
    unfold R
    simp only [mul_assoc]
    rw [← mul_assoc G G,hG.isIdempotentElem.eq]
  rw [e,matrixFiniteTrace_mul_comm d hd (hyperfilter ℕ) G, mul_assoc (P i * G * P j),
    hG.isIdempotentElem.eq]

/-- Theorem 5.1 supplies the simultaneous matched tuples by equality of laws.
Transport the quotient tuple to its faithful concrete model before taking
the spectral projections and the nonzero corner. -/
theorem matches_of_pair_transfer [NeZero m]
    (S : Trial (Index m)) (δ t : ℝ) (hp : 0 < δ) (hl : δ ≤ 1)
    (H : PairTransfers S.τ.toLinearMap t) : ∃ T, Matches S T δ t := by
  obtain ⟨d,hd,Y,hy,hyL,hyS⟩ := H (S.input δ t) (S.input_sa δ t)
  let U := hyperfilter ℕ
  let F := matrixFiniteEquiv d hd U Nat.hyperfilter_le_atTop
  let σ := matrixFinitePositiveTrace d hd U
  have ht (x) : σ (F x) = matrixUltratrace d hd U x :=
    matrixFiniteEquiv_trace d hd U Nat.hyperfilter_le_atTop x
  have hr (x) : σ.toLinearMap (F x) = matrixUltratraceLinear d hd U x := ht x
  apply matches_of_score S hp hl σ (matrixFiniteTrace_one d hd U)
    (matrixFiniteTrace_mul_comm d hd U) (fun a => (matrixFiniteTrace_faithful d hd U a).mp)
    (matrix_corner_test d hd) (fun i => F (Y i))
  · exact fun i => (hy i).map F
  · intro i k
    simp only [← map_pow, ht]
    exact hyL i k
  · simp only [PairScore, ← map_smul F, ← map_sub F, ← map_add F,
      ← map_pow F, ← map_mul F, hr]
    exact hyS

end SynchronousBinary.Tsirelson.Recovery
