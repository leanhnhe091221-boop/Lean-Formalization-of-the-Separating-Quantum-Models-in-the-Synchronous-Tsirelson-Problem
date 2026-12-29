import SynchronousBinary.Tsirelson.GlobalCriticalFixed
import SynchronousBinary.Tsirelson.GlobalCriticalBounds

/-! Lemma 12.2. Global minimality and quadratic growth at a
stationary physical perturbation. The constants are uniform over
matrix amplifications and diffuse finite factors. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
noncomputable section
namespace SynchronousBinary.Tsirelson.GlobalCritical
open scoped ComplexOrder CStarAlgebra
open Rigid Rigid.LinearRepair TracialGNS TracialUltrapower
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  (τ : B →ₚ[ℂ] ℂ)
open SmoothTrace
namespace Data

lemma Regular.mono {D : Data} {a b : ℝ} (h : D.Regular a) (hab : a ≤ b) :
    D.Regular b where
  symm := h.symm
  small i j := (h.small i j).trans hab
  cf := h.cf
  cg := h.cg
  remainder s hs t ht := (h.remainder s hs t ht).trans
    (mul_le_mul_of_nonneg_right hab (sq_nonneg _))

variable (D : Data) {n : ℕ} {F : Site n → Site n → B} {Y : Fin 4 → Mat n}

omit [PartialOrder B] [StarOrderedRing B] in
lemma residual_norm (hF : Rigid.MatrixUnits F) (hz : D.z = 2+2/size n) :
    ‖D.residual (shifted F Y)‖ ≤ shiftSize Y := by
  simp only [residual,hz,shifted,anchor,Finset.sum_add_distrib,base_sum hF,add_sub_cancel_left]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => shift_norm _ hF _)

lemma grad_norm_of_residual [Nontrivial B] {ε : ℝ} {R : Fin 4 → B}
    (hD : D.Regular ε) (hb : ∀ i, |D.b i| ≤ ε) (hg : ∀ t ∈ Interval, |D.g t| ≤ ε)
    (hs : ‖D.residual R‖ ≤ ε) (hr : Projections R) (i : Fin 4) :
    ‖D.grad R i‖ ≤ 7 * ε := by
  have hb' : ‖D.b i • (1:B)‖ ≤ ε := by simpa [norm_smul] using hb i
  have hq : ‖∑ j, D.c i j • R j‖ ≤ 4 * ε := by
    calc
      _ ≤ ∑ _j : Fin 4, ε := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
        rw [norm_smul,Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) ((hr j).norm_le _)).trans (hD.small i j))
      _ = _ := by simp
  have hf := gradient_bound (sum_sa hr) (sum_spectrum hr) hD.cg hg
  unfold grad
  refine (norm_add_le _ _).trans (le_trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add
      hs hb')) hq)) hf) ?_)
  linarith

lemma grad_norm [Nontrivial B] {ε : ℝ} (hF : Rigid.MatrixUnits F)
    (hz : D.z = 2+2/size n) (hD : D.Regular ε) (hb : ∀ i, |D.b i| ≤ ε)
    (hg : ∀ t ∈ Interval, |D.g t| ≤ ε) (hY : shiftSize Y ≤ ε)
    (hr : Projections (shifted F Y)) (i : Fin 4) :
    ‖D.grad (shifted F Y) i‖ ≤ 7 * ε := by
  exact D.grad_norm_of_residual hD hb hg ((D.residual_norm hF hz).trans hY) hr i

end Data

/-- Global conclusion of Lemma 12.2. The `Regular` assumption only
uses the scalar Taylor inequality on [0,4] and continuity there. -/
theorem lemma_12_2_global (n : ℕ) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ (B : Type) [CStarAlgebra B] [Nontrivial B]
      [PartialOrder B] [StarOrderedRing B] (τ : B →ₚ[ℂ] ℂ), Repairable τ →
      ∀ F : Site n → Site n → B, Rigid.MatrixUnits F →
      ∀ D : Data, D.z = 2+2/size n → D.Regular ε → (∀ i, |D.b i| ≤ ε) →
      (∀ t ∈ Interval, |D.g t| ≤ ε) →
      ∀ Y : Fin 4 → Mat n, shiftSize Y ≤ ε → Projections (shifted F Y) →
      (∀ i, Commute (D.grad (shifted F Y) i) (shifted F Y i)) →
        Coercive τ (D.energy τ) (shifted F Y) c := by
  obtain ⟨C,hC,hfix⟩ := anchor_fixed_bound n
  obtain ⟨K,hK,hmotion⟩ := physical_motion n
  obtain ⟨r,hr,h⟩ := radius C
  let ε := r / (K+7)
  have hε : 0 < ε := by unfold ε; positivity
  have heq : (K+7)*ε = r := by
    unfold ε
    field_simp
  have hkε : 0 < K*ε := mul_pos hK hε
  have hεr : ε ≤ r := by linarith
  obtain ⟨hr',hsmall⟩ := h r hr.le le_rfl
  refine ⟨ε,1/(8*(2*C)^2),hε,by positivity,?_⟩
  intro B _ _ _ _ τ hτ F hF D hz hD hb hg Y hY hR hc
  have ha : Projections (anchor F) := base_proj hF
  have hm := hmotion B τ hτ F hF Y r ((mul_le_mul_of_nonneg_left hY hK.le).trans
    (by linarith))
  have hd := D.dominates τ hτ.cyclic hr.le (hD.mono hεr) hR hc
    (fun i => (D.grad_norm hF hz hD hb hg hY hR i).trans (by linarith))
  exact global_lower_bound τ hτ hR ha (base_sum hF) hC hr.le hr' hsmall
    (hfix B τ hτ F hF) hm (D.invariant τ hτ.cyclic hD.cf) hd

end SynchronousBinary.Tsirelson.GlobalCritical
