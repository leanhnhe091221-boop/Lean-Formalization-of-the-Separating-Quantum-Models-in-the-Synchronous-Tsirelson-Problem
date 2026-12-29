import SynchronousBinary.Tsirelson.WordGeneratorSpectralProjector

/-! The ordered opposite matrix units can be contracted using only
their two spectral projections by switching the two column indices. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Rotation
open Matrix Rigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {n : ℕ} {L : Subfield ℝ} {σ : L ≃ₐ[ℚ] L}

abbrev Form (n : ℕ) := Rigid.Mat n →ₗ[ℝ] Rigid.Mat n →ₗ[ℝ] ℝ

def crossed (B : Form n) (P Q : Rigid.Mat n) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, P i l * Q k j * B (unitAt i j) (unitAt k l)

lemma contraction (B : Form n) (X Y : Rigid.Mat n) :
    B X Y = ∑ i, ∑ j, ∑ k, ∑ l, X i j * Y k l * B (unitAt i j) (unitAt k l) := by
  have h (W : Rigid.Mat n) : W = ∑ i, ∑ j, W i j • unitAt i j := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single W]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ext k l
    simp [unitAt,single_apply]
  conv_lhs =>
    rw [h X]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    rw [h Y]
  simp only [map_sum,map_smul,smul_eq_mul]
  simp only [Finset.mul_sum,mul_assoc]

lemma crossed_contraction (B : Form n) (U : Rigid.Mat n) (a b : Site n) :
    B (rot U a b) (rot U b a) = crossed B (rot U a a) (rot U b b) := by
  rw [contraction,crossed]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [rot_apply]
  ring

def CarriesForm (σ : L ≃ₐ[ℚ] L) (B C : Form n) : Prop :=
  ∀ i j k l, Carries σ (B (unitAt i j) (unitAt k l)) (C (unitAt i j) (unitAt k l))

namespace CarriesForm
variable {B C : Form n} {X Y P Q U V : Rigid.Mat n} {π : Equiv.Perm (Site n)}
    (hB : CarriesForm σ B C)
include hB

lemma eval (hX : CarriesMat σ X P) (hY : CarriesMat σ Y Q) :
    Carries σ (B X Y) (C P Q) := by
  rw [contraction,contraction]
  exact Carries.sum _ fun i => Carries.sum _ fun j => Carries.sum _ fun k =>
    Carries.sum _ fun l => ((hX i j).mul (hY k l)).mul (hB i j k l)

lemma cross (hX : CarriesMat σ X P) (hY : CarriesMat σ Y Q) :
    Carries σ (crossed B X Y) (crossed C P Q) := by
  rw [crossed,crossed]
  exact Carries.sum _ fun i => Carries.sum _ fun j => Carries.sum _ fun k =>
    Carries.sum _ fun l => ((hX i l).mul (hY k j)).mul (hB i j k l)

variable (hP : ∀ i, CarriesMat σ (rot U i i) (rot V (π i) (π i)))
include hP

lemma diag (i j : Site n) : Carries σ (H B U i j) (H C V (π i) (π j)) := by
  rw [H,H]
  exact ((hB.eval (hP i) (hP j)).add (hB.eval (hP j) (hP i))).div (Carries.two σ)

lemma opposite (i j : Site n) : Carries σ (N B U i j) (N C V (π i) (π j)) := by
  simp only [N,crossed_contraction]
  exact ((hB.cross (hP i) (hP j)).add (hB.cross (hP j) (hP i))).div (Carries.two σ)

lemma carries_M (o i j : Site n) :
    Carries σ (M B U o i j) (M C V (π o) (π i) (π j)) := by
  simp only [M,Equiv.apply_eq_iff_eq]
  exact ((((hB.diag hP i j).sub (hB.diag hP i o)).sub (hB.diag hP o j)).add
    (hB.diag hP o o)).sub
      (Carries.ite _ ((Carries.two σ).mul (hB.opposite hP i o)) (Carries.zero σ))

lemma carries_R (o i j : Site n) :
    Carries σ (R B U o i j) (R C V (π o) (π i) (π j)) := by
  simp only [R,Equiv.apply_eq_iff_eq]
  exact Carries.ite _ (Carries.zero σ)
    (((hB.opposite hP i j).sub (hB.opposite hP i o)).sub (hB.opposite hP o j))
end CarriesForm

lemma M_smul (t : ℝ) (B : Form n) (U : Rigid.Mat n) (o i j : Site n) :
    M (t • B) U o i j = t * M B U o i j := by
  simp only [M,H,N,LinearMap.smul_apply,smul_eq_mul]
  split <;> ring

lemma R_smul (t : ℝ) (B : Form n) (U : Rigid.Mat n) (o i j : Site n) :
    R (t • B) U o i j = t * R B U o i j := by
  simp only [R,N,LinearMap.smul_apply,smul_eq_mul]
  split <;> ring

end SynchronousBinary.Tsirelson.Word.Rotation
