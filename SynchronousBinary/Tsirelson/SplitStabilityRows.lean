import SynchronousBinary.Tsirelson.SplitStabilityEnergy

/-! Propagation of the corrected first axis to all five sites. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Split.Stability
open SynchronousBinary.Tsirelson.Split.Cycle

variable {A : Type*} [Ring A] [Algebra ℝ A]

def axis (U B : A) (i : Fin 5) := x i • U + y i • B

lemma axis_add (U B : A) :
    axis U B 1 + axis U B 2 - (φ-1) • axis U B 4 = 0 := by
  change ((-φ/2) • U + z • B) + (((φ-1)/2) • U + (-φ*z) • B) -
    (φ-1) • ((-φ/2) • U + (-z) • B) = 0
  calc
    _ = ((φ^2-φ-1)/2) • U := by module
    _ = 0 := by rw [φ_sq]; module

lemma axis_sum (U B : A) :
    axis U B 2 + φ • axis U B 3 + axis U B 4 = 0 := by
  change (((φ-1)/2) • U + (-φ*z) • B) + φ • (((φ-1)/2) • U + (φ*z) • B) +
    ((-φ/2) • U + (-z) • B) = 0
  calc
    _ = ((φ^2-φ-1)/2) • U + ((φ^2-φ-1)*z) • B := by module
    _ = 0 := by rw [φ_sq]; module

variable [StarRing A] [StarModule ℝ A] {τ : A →ₗ[ℝ] ℝ} {T : Fin 5 → A} {e : ℝ}

lemma outer_rows (h : TraceLaws τ) (U X Y B : A)
    (h₁ : err τ (X+Y+φ • U) ≤ 2*e)
    (h₂ : err τ ((2*z) • B - (X-Y)) ≤ 2056 * err τ (X+Y+φ • U)) :
    err τ (axis U B 1-X) ≤ 2057 * e ∧ err τ (axis U B 4-Y) ≤ 2057 * e := by
  let F := (2*z) • B - (X-Y)
  let E := X+Y+φ • U
  have a₁ : axis U B 1-X = (1/2:ℝ) • (F-E) := by
    change (-φ/2) • U + z • B - X = _
    dsimp only [F,E]
    module
  have a₄ : axis U B 4-Y = (-1/2:ℝ) • (F+E) := by
    change (-φ/2) • U + (-z) • B - Y = _
    dsimp only [F,E]
    module
  change err τ E ≤ _ at h₁
  change err τ F ≤ 2056 * err τ E at h₂
  rw [a₁,a₄,err_smul,err_smul]
  constructor
  · linarith only [err_sub h F E,h₁,h₂]
  · linarith only [err_add h F E,h₁,h₂]

lemma propagate (h : TraceLaws τ) {U B : A}
    (h₁ : err τ (axis U B 1 - T 1) ≤ 2057 * e)
    (h₄ : err τ (axis U B 4 - T 4) ≤ 2057 * e)
    (h₂ : err τ (T 1 + T 2 - (φ-1) • T 4) ≤ e)
    (h₃ : err τ (T 2 + φ • T 3 + T 4) ≤ 2*e) :
    err τ (axis U B 2 - T 2) ≤ 12346 * e ∧
    err τ (axis U B 3 - T 3) ≤ 53506 * e := by
  let E (i) := axis U B i - T i
  let R := T 1 + T 2 - (φ-1) • T 4
  let S := T 2 + φ • T 3 + T 4
  change err τ (E 1) ≤ _ at h₁
  change err τ (E 4) ≤ _ at h₄
  change err τ R ≤ _ at h₂
  change err τ S ≤ _ at h₃
  have eq₂ : E 2 = - (R + E 1 - (φ-1) • E 4) := by
    have he := axis_add U B
    dsimp only [E,R]
    rw [show axis U B 2 = (φ-1) • axis U B 4 - axis U B 1 by
      rw [← sub_eq_zero.mp he]; abel]
    rw [smul_sub]
    abel
  have eq₃ : φ • E 3 = -(S + E 2 + E 4) := by
    have he := eq_neg_of_add_eq_zero_left (axis_sum U B)
    dsimp only [E,S]
    rw [smul_sub,show φ • axis U B 3 = -axis U B 4 - axis U B 2 by rw [← he]; abel]
    abel
  have hb : err τ (E 2) ≤ 12346 * e := by
    rw [eq₂,err_neg]
    apply (err_sub h _ _).trans
    rw [err_smul]
    have hm := mul_le_of_le_one_left (h.pos (E 4))
      (show (φ-1)^2 ≤ 1 by nlinarith [φ_sq,φ_large])
    linarith only [hm,err_add h R (E 1),h₁,h₄,h₂]
  refine ⟨hb,?_⟩
  have hc : err τ (E 3) ≤ err τ (φ • E 3) := by
    rw [err_smul]
    exact le_mul_of_one_le_left (h.pos _) (by linarith only [φ_sq,φ_large])
  apply hc.trans
  rw [eq₃,err_neg]
  linarith only [err_add h (S+E 2) (E 4),err_add h S (E 2),hb,h₄,h₃]

theorem row_bound (h : TraceLaws τ) (ht : ∀ i, IsSelfAdjoint (T i))
    (he : energy τ T ≤ e) {B : A}
    (hb : err τ ((2*z) • B - (T 1-T 4)) ≤ 2056 * err τ (T 1+T 4+φ • T 0)) :
    ∀ i, err τ (axis (T 0) B i - T i) ≤ 53506 * e := by
  obtain ⟨h₀,ha,hb'⟩ := energy_relations h ht he
  have he₀ := (h.pos _).trans ha
  obtain ⟨h₁,h₄⟩ := outer_rows h _ _ _ _ h₀ hb
  obtain ⟨h₂,h₃⟩ := propagate h h₁ h₄ ha hb'
  intro i
  fin_cases i
  · change err τ ((1:ℝ) • T 0 + (0:ℝ) • B - T 0) ≤ _
    rw [one_smul,zero_smul,add_zero,sub_self,err_zero]
    positivity
  · exact h₁.trans (by linarith only [he₀])
  · exact h₂.trans (by linarith only [he₀])
  · exact h₃
  · exact h₄.trans (by linarith only [he₀])

end SynchronousBinary.Tsirelson.Split.Stability
