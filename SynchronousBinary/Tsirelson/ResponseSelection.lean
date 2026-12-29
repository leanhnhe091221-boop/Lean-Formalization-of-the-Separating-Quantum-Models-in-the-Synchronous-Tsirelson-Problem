import SynchronousBinary.Tsirelson.DualTransfer
import SynchronousBinary.VonNeumannPositivePartTrace
import Mathlib.Topology.Sequences

/-! §16.3. Equality at a spectral cut, selection by the first variation,
and the contradiction with the gap of Lemma 16.2. The analytic input is
recorded as a compact set of first and second variations. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
noncomputable section
namespace SynchronousBinary.Tsirelson.Response
open Filter Topology MatrixAnalysis TracialPositivePart VonNeumannOrder
open scoped ComplexOrder CStarAlgebra

section Gap
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (cyc : ∀ a b, τ (a*b)=τ (b*a))
    (faith : ∀ a, τ (star a*a) = 0 → a = 0)

include cyc faith

theorem vanishing_pairing (Q X : A) (hq : IsStarProjection Q) (hx : 0 ≤ X)
    (h : (τ (Q*X)).re = 0) : Q*X = 0 := by
  let S := CFC.sqrt X
  have hS : S*S = X := CFC.sqrt_mul_sqrt_self X hx
  have hs : star S = S := (CFC.sqrt_nonneg X).isSelfAdjoint.star_eq
  have hz : Q*S = 0 := by
    apply faith
    apply Complex.ext
    · have he : τ (star (Q*S)*(Q*S)) = τ (Q*X) := by
        rw [star_mul, hs, hq.isSelfAdjoint.star_eq, mul_assoc S Q,
          ← mul_assoc Q Q, hq.isIdempotentElem.eq, cyc S, mul_assoc, hS]
      exact (congrArg Complex.re he).trans h
    · exact (Complex.nonneg_iff.mp (τ.map_nonneg (star_mul_self_nonneg _))).2.symm
  rw [← hS, ← mul_assoc, hz, zero_mul]

theorem cut_saturation (Q X : A) (hq : IsStarProjection Q) (hx : IsSelfAdjoint X)
    (he : (τ (Q*X)).re = (τ X⁺).re) : Q * X = X⁺ := by
  have hp := projection_pairing_nonneg τ cyc (1-Q) X⁺ hq.one_sub (CFC.posPart_nonneg X)
  have hn := projection_pairing_nonneg τ cyc Q X⁻ hq (CFC.negPart_nonneg X)
  have hsplit : (τ (Q*X)).re = (τ (Q*X⁺)).re - (τ (Q*X⁻)).re := by
    rw [← Complex.sub_re, ← map_sub, ← mul_sub, CFC.posPart_sub_negPart X hx]
  have ht : (τ ((1-Q)*X⁺)).re = (τ X⁺).re - (τ (Q*X⁺)).re := by
    rw [sub_mul, one_mul, map_sub, Complex.sub_re]
  have h₁ := vanishing_pairing τ cyc faith (1-Q) X⁺ hq.one_sub (CFC.posPart_nonneg X)
    (by linarith only [hp,hn,he,hsplit,ht])
  have h₂ := vanishing_pairing τ cyc faith Q X⁻ hq (CFC.negPart_nonneg X)
    (by linarith only [hp,hn,he,hsplit,ht])
  rw [sub_mul, one_mul, sub_eq_zero] at h₁
  calc
    Q * X = Q * (X⁺ - X⁻) := by rw [CFC.posPart_sub_negPart X hx]
    _ = X⁺ := by rw [mul_sub,h₂,sub_zero,← h₁]

end Gap

section Order
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
    (cyc : ∀ a b, τ (a*b)=τ (b*a)) (faith : ∀ a, τ (star a*a) = 0 → a = 0)
local notation "A" => N.toStarSubalgebra
include cyc faith

/-- A gap means that X−uI is invertible. For a finite family of gaps,
strictly positive weights force every cut at once. -/
theorem order_saturation {ι : Type*} [Fintype ι] (X : A) (hx : IsSelfAdjoint X)
    (Q : ι → A) (hq : ∀ i, IsStarProjection (Q i))
    (u w : ι → ℝ) (hw : ∀ i, 0 < w i) (hu : ∀ i, IsUnit (X - u i • (1:A))) :
    let Y := fun i => X - u i • (1:A)
    let g := ∑ i, w i * ((τ (Y i)⁺).re - (τ (Q i * Y i)).re)
    0 ≤ g ∧ (g = 0 ↔ ∀ i, Q i = support N (Y i)⁺) := by
  let Y := fun i => X - u i • (1:A)
  have hy (i : ι) : IsSelfAdjoint (Y i) :=
    hx.sub ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _))
  have hn (i : ι) : 0 ≤ w i * ((τ (Y i)⁺).re - (τ (Q i * Y i)).re) :=
    mul_nonneg (hw i).le (sub_nonneg.mpr
      (projection_pairing_le_posPart τ cyc (Q i) (Y i) (hq i) (hy i)))
  refine ⟨Finset.sum_nonneg (fun i _ => hn i), ?_, ?_⟩
  · intro he i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp he i (Finset.mem_univ i)
    have eq := (sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (hw i).ne')).symm
    have hs : IsUnit (Y i) := hu i
    apply hs.mul_right_cancel
    exact (cut_saturation τ cyc faith (Q i) (Y i) (hq i) (hy i) eq).trans
      (positive_support_mul N (Y i) (hy i)).symm
  · intro he
    apply Finset.sum_eq_zero
    intro i _
    change w i * ((τ (Y i)⁺).re - (τ (Q i * Y i)).re) = 0
    have hqi : Q i = support N (Y i)⁺ := he i
    rw [hqi, positive_support_mul N _ (hy i), sub_self, mul_zero]

end Order

/-- Remove the common constant and divide (16.1) by t. -/
theorem taylor_comparison (F G c a b x y t C : ℝ) (ht : 0 < t) (hle : G ≤ F)
    (hf : |F - (c + t*a + t^2*b/2)| ≤ C*t^3)
    (hg : |G - (c + t*x + t^2*y/2)| ≤ C*t^3) :
    x + t*y/2 ≤ a + t*b/2 + 2*C*t^2 := by
  apply le_of_mul_le_mul_left _ ht
  linarith only [hle, (abs_le.mp hf).2, (abs_le.mp hg).1]

/-- The compact set contains pairs of first and second Taylor coefficients.
The second coefficient is selected only on the minimizing face of the first. -/
theorem select_second_order (K : Set (ℝ × ℝ)) (hk : IsCompact K)
    (a b C : ℝ) (horder : ∀ x ∈ K, a ≤ x.1) (t : ℕ → ℝ)
    (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    (htrial : ∀ n, ∃ x ∈ K, x.1 + t n*x.2/2 ≤ a + t n*b/2 + C*(t n)^2) :
    ∃ x ∈ K, x.1 = a ∧ x.2 ≤ b := by
  choose p hp he using htrial
  obtain ⟨x,hx,φ,hφ,hlim⟩ := hk.tendsto_subseq hp
  have h₁ := hlim.fst_nhds
  have h₂ := hlim.snd_nhds
  have h₃ := ht0.comp hφ.tendsto_atTop
  have h₄ := le_of_tendsto_of_tendsto'
    (h₁.add ((h₃.mul h₂).div_const 2))
    (((tendsto_const_nhds (x := a)).add ((h₃.mul_const b).div_const 2)).add
      ((h₃.pow 2).const_mul C)) (fun n => he (φ n))
  have hs (n : ℕ) : (p n).2 ≤ b + 2*C*t n := by
    apply le_of_mul_le_mul_left _ (ht n)
    linarith only [he n,horder _ (hp n)]
  have h₅ := le_of_tendsto_of_tendsto' h₂
    ((h₃.const_mul (2*C)).const_add b) (fun n => hs (φ n))
  exact ⟨x,hx,le_antisymm (by simpa using h₄) (horder _ hx),by simpa using h₅⟩

open SynchronousBinary.Tsirelson.Dual

def clusterShift {A : Type*} [Ring A] [Algebra ℂ A] (centers : Ix → ℝ) (δ : ℝ)
    (Z : Ix → A) (i : Ix) : A := (centers i : ℂ) • (1:A) + (δ : ℂ) • Z i

/-- Constant and linear terms in the cluster expansion cancel by equality
of the individual first moments. -/
theorem shift_cancel {A B : Type*} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    (τ : A →ₗ[ℂ] ℂ) (θ : B →ₗ[ℂ] ℂ) (hτ : τ 1 = 1) (hθ : θ 1 = 1)
    (centers : Ix → ℝ) (δ : ℝ) (M : Coeff) (Z : Ix → A) (W : Ix → B)
    (hm : ∀ i, (θ (W i)).re = (τ (Z i)).re) :
    trScore θ M (clusterShift centers δ W) - trScore τ M (clusterShift centers δ Z) =
      δ^2 * (trScore θ M W - trScore τ M Z) := by
  unfold trScore
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [clusterShift, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    map_add, map_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, hτ,hθ,hm]
  ring

/-- Exact inputs from (16.1) and the identification of the ordered spectral
clusters. Only compactness of the *two* coefficients is required. -/
def ClusterComparison {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (τ : A →ₚ[ℂ] ℂ) (M : Coeff) (Z : Ix → A) : Prop :=
  ∃ (K : Set (ℝ × ℝ)) (a b C : ℝ) (t : ℕ → ℝ) (centers : Ix → ℝ) (δ : ℝ),
    IsCompact K ∧ (∀ x ∈ K, a ≤ x.1) ∧ (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
    0 < δ ∧ (∀ n, ∃ x ∈ K, x.1 + t n*x.2/2 ≤ a + t n*b/2 + C*(t n)^2) ∧
    ∀ x ∈ K, x.1 = a → ∃ (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) (W : Ix → Limit d),
      Matches τ Z d hd W ∧ (∑ i, W i) = 0 ∧
      5*(x.2-b) = trScore (matrixUltratrace d hd (hyperfilter ℕ)) M (clusterShift centers δ W) -
        trScore τ M (clusterShift centers δ Z)

theorem extract_competitor {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1 = 1) (M : Coeff) (Z : Ix → A)
    (h : ClusterComparison τ M Z) :
    ∃ (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) (W : Ix → Limit d),
      Matches τ Z d hd W ∧ (∑ i, W i) = 0 ∧
      trScore (matrixUltratrace d hd (hyperfilter ℕ)) M W ≤ trScore τ M Z := by
  obtain ⟨K,a,b,C,t,centers,δ,hk,ho,ht,ht0,hδ,hn,hface⟩ := h
  obtain ⟨x,hx,he,hb⟩ := select_second_order K hk a b C ho t ht ht0 hn
  obtain ⟨d,hd,W,hm,hs,hq⟩ := hface x hx he
  let θ := matrixUltratraceLinear d hd (hyperfilter ℕ)
  have hθ : θ 1 = 1 := matrixUltratrace_one d hd (hyperfilter ℕ)
  have h₁ (i : Ix) : (θ (W i)).re = (τ.toLinearMap (Z i)).re := by
    change (matrixUltratrace d hd (hyperfilter ℕ) (W i)).re = (τ (Z i)).re
    simpa only [pow_one] using hm.2 i 1
  have h₂ := shift_cancel τ.toLinearMap θ hτ hθ centers δ M Z W h₁
  have heq : 5*(x.2-b) = δ^2 * (trScore (matrixUltratrace d hd (hyperfilter ℕ)) M W -
      trScore τ M Z) := hq.trans h₂
  refine ⟨d,hd,W,hm,hs,sub_nonpos.mp ?_⟩
  apply nonpos_of_mul_nonpos_right _ (sq_pos_of_pos hδ)
  rw [←heq]
  linarith

/-- Close §16.3 against the §16.2 obstruction once the geometric cluster
comparison is supplied. -/
theorem no_cycle_gap_of_clusters {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1 = 1) (ht : ∀ x y, τ (x*y) = τ (y*x))
    (M : Coeff) (sym : ∀ i j, M i j = M j i) (signs : ∀ i, diff M i (i+2) < 0)
    (comparison : ∀ Z : Ix → A, (∀ i, IsSelfAdjoint (Z i)) →
      (∑ i, Z i) = 0 → ClusterComparison τ M Z)
    (X : Ix → A) (hx : ∀ i, IsSelfAdjoint (X i)) (hs : ∀ i, FiniteSteps (X i))
    {η : ℝ} (hη : 0 < η) :
    ¬ ∀ (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) (Y : Ix → Limit d),
      Matches τ X d hd Y → trCycle τ X + η ≤ trCycle (matrixUltratrace d hd (hyperfilter ℕ)) Y := by
  intro gap
  obtain ⟨Z,hz,h0,hpos,hg⟩ := matrix_limit_gap τ hτ ht M sym signs X hx hs hη gap
  obtain ⟨d,hd,W,hm,hw,hq⟩ := extract_competitor τ hτ M Z (comparison Z hz h0)
  linarith only [hg d hd W hm hw,hq,hpos]

end SynchronousBinary.Tsirelson.Response
