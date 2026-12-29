import SynchronousBinary.Tsirelson.ContrastBounds
import SynchronousBinary.Tsirelson.GlobalCriticalRotation

/-! Equation (12.6) and the corresponding trial bound. We use the exact
quadratic expansion both before and after a Cayley rotation. The spectral
Taylor remainder is bounded by γ times the squared displacement, with γ
tending to zero, so no operator-norm bound on the competitor velocity enters. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.GlobalCritical
open scoped ComplexOrder CStarAlgebra
open Rigid Rigid.LinearRepair TracialGNS TracialUltrapower Filter Topology
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {B : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Nontrivial B]
  (τ : B →ₚ[ℂ] ℂ) {D : Data} {R W : Fin 4 → B} {C t γ η : ℝ}

structure TangentBound (R W : Fin 4 → B) (C : ℝ) : Prop where
  sa : ∀ i, IsSelfAdjoint (W i)
  eqn : ∀ i, W i * R i + R i * W i = W i
  norm : ∀ i, ‖W i‖ ≤ C

omit [PartialOrder B] [StarOrderedRing B] [Nontrivial B] in
theorem TangentBound.neg (h : TangentBound R W C) : TangentBound R (-W) C where
  sa i := (h.sa i).neg
  eqn i := by simp only [Pi.neg_apply,neg_mul,mul_neg,←neg_add,h.eqn]
  norm i := by simpa using h.norm i

private theorem parameters (C A η : ℝ) (hc : 1 ≤ C) (ha : 0 < A) (he : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t γ : ℝ, 0 < t → t < δ → 0 ≤ γ → γ < δ →
      A*t^2 ≤ η*t ∧ A*t^2 ≤ C*t ∧
        56 * (3*C*t) * (A*t^2) + γ * (4*(3*C*t))^2 ≤ η/2*t^2 := by
  have hcp : 0 < C := by linarith
  let k := 56 * (3*C) * A + (4*(3*C))^2
  have hk : 0 < k := by unfold k; positivity
  let δ := min (min (η/A) (C/A)) (η/2/k)
  refine ⟨δ,by unfold δ; positivity,?_⟩
  intro t γ ht ht' _ hg
  have h₁ : A*t ≤ η := by
    rw [mul_comm]
    exact (le_div_iff₀ ha).mp (ht'.le.trans ((min_le_left ..).trans (min_le_left ..)))
  have h₂ : A*t ≤ C := by
    rw [mul_comm]
    exact (le_div_iff₀ ha).mp (ht'.le.trans ((min_le_left ..).trans (min_le_right ..)))
  have h₃ : δ*k ≤ η/2 := (le_div_iff₀ hk).mp (min_le_right ..)
  refine ⟨by nlinarith only [mul_le_mul_of_nonneg_right h₁ ht.le],
    by nlinarith only [mul_le_mul_of_nonneg_right h₂ ht.le],?_⟩
  have h₄ : 56 * (3*C) * A * t + γ * (4*(3*C))^2 ≤ η/2 := by
    unfold k at h₃
    linarith only [h₃,mul_le_mul_of_nonneg_left ht'.le
      (by positivity : 0 ≤ 56 * (3*C) * A),
      mul_le_mul_of_nonneg_right hg.le (sq_nonneg (4*(3*C)))]
  linarith only [mul_le_mul_of_nonneg_right h₄ (sq_nonneg t)]

private theorem rotated_energy
    (hτ : τ 1 = 1) (cyc : ∀ x y, τ (x*y) = τ (y*x))
    (h : D.Control R γ) {P Z : Fin 4 → B} {A : ℝ}
    (hz : Projections Z) (hw : TangentBound R W C) (ht : 0 < t)
    (hc : 1 ≤ C) (ha : 0 < A)
    (hp : ∀ i, two τ (P i-R i) ≤ C*t)
    (he : ∀ i, two τ (Z i-R i-((P i-R i) + t • W i)) ≤ A*t^2)
    (hC : A*t^2 ≤ C*t)
    (hη : 56 * (3*C*t) * (A*t^2) + γ * (4*(3*C*t))^2 ≤ η/2*t^2) :
    let Y := P-R+t • W
    |D.energy τ Z - D.energy τ R - D.bilin τ R Y Y / 2| ≤ η/2*t^2 := by
  let Y := P-R+t • W
  have hcp : 0 < C := by linarith
  have hy i : two τ (Y i) ≤ 2*(C*t) := by
    rw [two_mul]
    apply (two_add τ _ _).trans
    refine add_le_add (hp i) ((traceTwoNorm_le τ hτ _).trans ?_)
    rw [Pi.smul_apply,norm_smul, Real.norm_of_nonneg ht.le,mul_comm C]
    exact mul_le_mul_of_nonneg_left (hw.norm i) ht.le
  refine (h.energy_bound τ cyc hz (by positivity : 0 ≤ 3*C*t) (by positivity : 0 ≤ A*t^2)
    ?_ (fun i => (hy i).trans (by linarith [mul_pos hcp ht])) he).trans hη
  intro i
  have h₁ := (two_add τ (Z i-R i-Y i) (Y i)).trans (add_le_add (he i) (hy i))
  rw [sub_add_cancel] at h₁
  linarith


/-- Uniform two-sided comparison using a trial of bounded operator norm,
and with no operator-norm hypothesis on the rescaled displacement of P. -/
theorem smooth_comparison (C η : ℝ) (hc : 1 ≤ C) (he : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ {B : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Nontrivial B]
      (τ : B →ₚ[ℂ] ℂ), τ 1 = 1 → (∀ x y, τ (x*y) = τ (y*x)) →
    ∀ {D : Data} {R W : Fin 4 → B} {t γ : ℝ},
    0 < t → t < δ → γ < δ → D.Control R γ → TangentBound R W C →
    (∃ Z : Fin 4 → B, Projections Z ∧
      (∀ i, two τ (Z i-R i-t • W i) ≤ η*t) ∧
      (D.energy τ Z - D.energy τ R)/t^2 ≤ D.bilin τ R W W / 2 + η) ∧
    ((∀ Z, Projections Z → D.energy τ R ≤ D.energy τ Z) →
      ∀ P, Projections P → (∀ i, two τ (P i-R i) ≤ C*t) →
        D.bilin τ R W (t⁻¹ • (P-R)) - D.bilin τ R W W / 2 ≤
          (D.energy τ P - D.energy τ R)/t^2 + η) := by
  obtain ⟨A,ε,ha,hε,hrot⟩ := rotate_estimate C hc
  obtain ⟨δ,hδ,hh⟩ := parameters C A η hc ha he
  refine ⟨min δ ε, lt_min hδ hε,?_⟩
  intro B _ _ _ _ τ hτ cyc D R W t γ ht ht' hg h hw
  obtain ⟨he₁,he₂,he₃⟩ := hh t γ ht (lt_min_iff.mp ht').1 h.nonneg
    (lt_of_lt_of_le hg (min_le_left ..))
  have ht₂ : 0 < t^2 := by positivity
  have perturb (P V : Fin 4 → B) (hp : Projections P) (hv : TangentBound R V C)
      (hb : ∀ i, two τ (P i-R i) ≤ C*t) :
      ∃ Z : Fin 4 → B, Projections Z ∧
        (∀ i, two τ (Z i-R i-((P i-R i) + t • V i)) ≤ η*t) ∧
        let Y := P-R+t • V
        |D.energy τ Z - D.energy τ R - D.bilin τ R Y Y / 2| ≤ η/2*t^2 := by
    choose Z hz he' using fun i =>
      hrot τ hτ cyc _ _ _ (hp i) (h.proj i) (hv.sa i) (hv.eqn i) (hv.norm i)
        t ht (lt_min_iff.mp ht').2 (hb i)
    exact ⟨Z,hz,fun i => (he' i).trans he₁,
      rotated_energy τ hτ cyc h hz hv ht hc ha hb he' he₂ he₃⟩
  constructor
  · have hc' : 0 ≤ C*t := mul_nonneg (zero_le_one.trans hc) ht.le
    obtain ⟨Z,hz,he',hZ⟩ := perturb R W h.proj hw (fun i => by simpa [two] using hc')
    simp only [sub_self, zero_add] at he' hZ
    rw [D.bilin_square_smul τ cyc h.symm] at hZ
    refine ⟨Z,hz,he',(div_le_iff₀ ht₂).mpr ?_⟩
    linarith only [(abs_le.mp hZ).2,mul_pos he ht₂]
  · intro hmin P hp hb
    obtain ⟨Z,hz,_,hZ⟩ := perturb P (-W) hp hw.neg hb
    dsimp only at hZ
    rw [smul_neg,← sub_eq_add_neg,D.bilin_square_sub τ cyc h.symm,
      D.bilin_square_smul τ cyc h.symm, D.bilin_smul] at hZ
    have hP : |D.energy τ P - D.energy τ R - D.bilin τ R (P-R) (P-R) / 2| ≤ η/2*t^2 := by
      have hc' : 0 < C := by linarith
      have hb' (i : Fin 4) : two τ (P i-R i) ≤ 3*C*t := (hb i).trans
        (by linarith [mul_pos hc' ht])
      refine (h.energy_bound τ cyc hp (by positivity : 0 ≤ 3*C*t)
        (by positivity : 0 ≤ A*t^2) hb' hb' ?_).trans he₃
      intro i
      simp only [sub_self,two,map_zero,norm_zero]
      positivity
    rw [D.bilin_symm τ cyc h.symm R W,D.bilin_smul,D.bilin_symm τ cyc h.symm R (P-R) W,
      ← sub_le_iff_le_add,le_div_iff₀ ht₂]
    have eq (x : ℝ) : (t⁻¹*x)*t^2 = t*x := by field_simp
    rw [sub_mul,sub_mul,eq]
    linarith only [(abs_le.mp hZ).2, (abs_le.mp hP).1, hmin Z hz]

end SynchronousBinary.Tsirelson.GlobalCritical

