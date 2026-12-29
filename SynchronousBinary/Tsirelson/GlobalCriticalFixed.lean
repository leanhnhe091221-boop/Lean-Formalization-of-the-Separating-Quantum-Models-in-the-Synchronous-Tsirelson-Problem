import SynchronousBinary.Tsirelson.GlobalCriticalAbsorb
import SynchronousBinary.Tsirelson.RigidPhysicalBase

/-! Lemma 12.2. Uniform constants from Lemma 7.3 and the finite
physical algebra. The displacement is measured on the actual d by d
physical matrices, independently of their multiplicity. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
noncomputable section
namespace SynchronousBinary.Tsirelson.GlobalCritical
open scoped ComplexOrder CStarAlgebra
open Rigid Rigid.LinearRepair TracialGNS TracialUltrapower
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  (τ : B →ₚ[ℂ] ℂ)
variable {n : ℕ}

def anchor (F : Site n → Site n → B) (i : Fin 4) := base F (Band.sPhys n i)

def mass (Y : Mat n) := ∑ i, ∑ j, |Y i j|

def shiftSize (Y : Fin 4 → Mat n) := ∑ i, mass (Y i)

def shifted (F : Site n → Site n → B) (Y : Fin 4 → Mat n) (i : Fin 4) :=
  anchor F i + Rigid.amplify F (Y i)

omit [PartialOrder B] [StarOrderedRing B] in
lemma shift_norm (F : Site n → Site n → B) (hF : Rigid.MatrixUnits F) (Y : Mat n) :
    ‖Rigid.amplify F Y‖ ≤ mass Y := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hF.norm_le _ _)

lemma mass_nonneg (Y : Mat n) : 0 ≤ mass Y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma size_nonneg (Y : Fin 4 → Mat n) : 0 ≤ shiftSize Y :=
  Finset.sum_nonneg fun _ _ => mass_nonneg _

lemma anchor_fixed_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : Type) [CStarAlgebra B] [Nontrivial B]
      [PartialOrder B] [StarOrderedRing B] (τ : B →ₚ[ℂ] ℂ), Repairable τ →
      ∀ F : Site n → Site n → B, Rigid.MatrixUnits F →
        FixedBound τ (anchor F) (2+2/size n) C := by
  obtain ⟨C,hC,h⟩ := repair_bound.{0} n
  refine ⟨2*C+1,by positivity,?_⟩
  intro B _ _ _ _ τ hτ F hF P hp
  obtain ⟨u,hi,hf,hu⟩ := h _ τ hτ F hF _ _ _ _ (hp 0) (hp 1) (hp 2) (hp 3)
  let w : unitary B := ⟨u,hi,hf⟩
  have hd : Real.sqrt (distSq τ P (rotate w (anchor F))) ≤
      C * two τ ((∑ i, P i) - (2+2/size n) • (1:B)) := by
    rw [distSq, Fin.sum_univ_four,Fin.sum_univ_four]
    exact hu
  refine ⟨w,?_⟩
  have hs := (dist₁_bounds τ P (rotate w (anchor F))).2
  have hpos : 0 ≤ distSq τ P (rotate w (anchor F)) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he := Real.sq_sqrt hpos
  have hh : dist₁ τ P (rotate w (anchor F)) ≤
      2 * Real.sqrt (distSq τ P (rotate w (anchor F))) := by
    nlinarith only [he,hs,Real.sqrt_nonneg (distSq τ P (rotate w (anchor F)))]
  linarith only [hd,hh,show 0 ≤ two τ ((∑ i, P i) - (2+2/size n) • (1:B)) from norm_nonneg _]

theorem physical_motion (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (B : Type) [CStarAlgebra B] [Nontrivial B]
      [PartialOrder B] [StarOrderedRing B] (τ : B →ₚ[ℂ] ℂ), Repairable τ →
      ∀ F : Site n → Site n → B, Rigid.MatrixUnits F →
        ∀ (Y : Fin 4 → Mat n) (δ : ℝ), K * shiftSize Y ≤ δ →
          SmallMotion τ (anchor F) (shifted F Y) δ := by
  obtain ⟨K,hK,h⟩ := physical_bound.{0} n
  refine ⟨K+1,by positivity,?_⟩
  intro B _ _ _ _ τ hτ F hF Y δ hδ
  have hh (i) : shifted F Y i - anchor F i = Rigid.amplify F (Y i) :=
    add_sub_cancel_left _ _
  constructor
  · intro i
    rw [hh]
    have hi : mass (Y i) ≤ shiftSize Y :=
      Finset.single_le_sum (fun j _ => mass_nonneg (Y j)) (Finset.mem_univ i)
    exact (shift_norm F hF _).trans (hi.trans (by
      linarith only [hδ,mul_nonneg hK.le (size_nonneg Y)]))
  · intro u
    rw [dist₁_symm,dist₁_symm τ (anchor F)]
    have hδ' : K * shiftSize Y ≤ δ :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (size_nonneg Y)).trans hδ
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hδ' (dist₁_nonneg τ _ _))
    unfold shiftSize
    rw [Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [rotate,Pi.sub_apply,hh]
    exact h _ τ hτ F hF u u.property.1 u.property.2 (Y i)

end SynchronousBinary.Tsirelson.GlobalCritical
