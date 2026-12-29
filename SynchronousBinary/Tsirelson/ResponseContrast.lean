import SynchronousBinary.Tsirelson.ResponseFace
import SynchronousBinary.Tsirelson.ResponseHessian

/-! Recover the coefficient expansion from the values on eᵢ−eⱼ only.
This avoids extending (13.3) outside the zero-sum subspace. -/
set_option maxHeartbeats 900000
noncomputable section
namespace SynchronousBinary.Tsirelson.Response
open Filter Topology
open scoped RealInnerProductSpace
variable {d : ℕ}

def contrast (M : Data d) : Data d := fun i j => M i i + M j j - 2 * M i j

def means (M : Data d) (i : Fin d) : ℝ := (∑ j, M i j) / d

def reconstruct (C : Data d) : Data d :=
  fun i j => (means C i + means C j - (∑ k, means C k)/d - C i j)/2

theorem reconstruct_continuous (d : ℕ) :
    Continuous (reconstruct (d := d)) := by
  unfold reconstruct means
  fun_prop

theorem contrast_reconstruct (M : Data d) :
    contrast (reconstruct (contrast M)) = contrast M := by
  funext i j
  simp only [contrast, reconstruct]
  ring

theorem reconstruct_contrast (hd : 0 < d) (M : Data d) (h : ∀ i, ∑ j, M i j = 0) :
    reconstruct (contrast M) = M := by
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hm (i : Fin d) : means (contrast M) i = M i i + (∑ j, M j j) / d := by
    simp only [means, contrast, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
      h, mul_zero, sub_zero]
    field_simp
  have ht : (∑ i, means (contrast M) i) / d = 2 * (∑ j, M j j) / d := by
    simp only [hm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  funext i j
  rw [reconstruct, ht, hm, hm, contrast]
  ring

/-- Pairwise tests on the zero-sum hyperplane suffice for Lemma 13.1.
No derivative of an eigenbasis or choice of extension in the normal direction
is required. -/
theorem transfer_of_contrasts (hd : 0 < d) (ε : ℕ → ℝ)
    (hp : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    (A : ℕ → Data d) (M : Data d)
    (hzero : ∀ n i, ∑ j, A n i j = 0)
    (hlim : ∀ i j, Tendsto (fun n =>
      (contrast (centered d) i j - contrast (A n) i j) / ε n)
        atTop (𝓝 (contrast M i j))) (ht : ∀ n, Transfers (A n)) :
    FaceTransfers M := by
  let B : ℕ → Data d := fun n i j => (centered d i j - A n i j) / ε n
  have ha (n : ℕ) (i j : Fin d) : A n i j = centered d i j - ε n * B n i j := by
    unfold B
    rw [mul_div_cancel₀ _ (hp n).ne', sub_sub_cancel]
  have hz (n : ℕ) (i : Fin d) : ∑ j, B n i j = 0 := by
    have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    simp only [B, ← Finset.sum_div, Finset.sum_sub_distrib, hzero, centered,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, div_self hd', sub_self, zero_div]
  have hc : Tendsto (fun n => contrast (B n)) atTop (𝓝 (contrast M)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    apply (hlim i j).congr'
    filter_upwards with n
    simp only [contrast, B]
    ring
  have hb : Tendsto B atTop (𝓝 (reconstruct (contrast M))) := by
    apply (((reconstruct_continuous d).tendsto _).comp hc).congr'
    exact Eventually.of_forall fun n => reconstruct_contrast hd _ (hz n)
  apply (transfer_first_variation hd ε hp hε A B _ ha hb ht).congr
  intro i j
  exact congrFun (congrFun (contrast_reconstruct M) i) j

section Variation
variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ Y]

/-- A limit form of (13.3), allowing the input, lift and summation map to
vary with the physical base point. -/
theorem variation_limit (ε : ℕ → ℝ) (hp : ∀ n, 0 < ε n)
    (hε : Tendsto ε atTop (𝓝 0)) (c D : ℝ) (hc : 0 < c)
    (H T : ℕ → V →ₗ[ℝ] V) (S : ℕ → V →ₗ[ℝ] Y)
    (y : ℕ → Y) (v w : ℕ → V)
    (hH : ∀ n, (H n).IsSymmetric)
    (hcoerce : ∀ n z, c * ‖z‖ ^ 2 ≤ ⟪H n z, z⟫)
    (hpert : ∀ n z, H n z = (S n).adjoint (S n z) + ε n • T n z)
    (hv : ∀ n, S n (v n) = y n) (hw : ∀ n, H n (w n) = (S n).adjoint (y n))
    (hb : ∀ n, ‖T n (v n)‖ ^ 2 ≤ D)
    (m : ℝ) (hm : Tendsto (fun n => ⟪T n (v n), v n⟫) atTop (𝓝 m)) :
    Tendsto (fun n => (‖y n‖ ^ 2 - ⟪y n, S n (w n)⟫) / ε n) atTop (𝓝 m) := by
  let f n := (‖y n‖ ^ 2 - ⟪y n, S n (w n)⟫) / ε n
  let g n := ⟪T n (v n), v n⟫
  have hbound (n : ℕ) : 0 ≤ g n - f n ∧ g n - f n ≤ ε n * D / c := by
    obtain ⟨h₁,h₂⟩ := first_variation (S n) (T n) (ε n) c hc (hH n) (hcoerce n)
      (hpert n) (y n) (v n) (w n) (hv n) (hw n)
    have e : (g n - f n) * ε n =
        ⟪y n, S n (w n)⟫ - (‖y n‖^2 - ε n * ⟪T n (v n), v n⟫) := by
      unfold f g
      rw [sub_mul, div_mul_cancel₀ _ (hp n).ne']
      ring
    constructor
    · apply le_of_mul_le_mul_right _ (hp n)
      rwa [zero_mul, e]
    · apply le_of_mul_le_mul_right _ (hp n)
      rw [e, div_mul_eq_mul_div, show ε n*D*ε n = ε n^2*D by ring]
      exact h₂.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hb n) (sq_nonneg _)) hc.le)
  have ht := (hε.mul_const D).div_const c
  rw [zero_mul, zero_div] at ht
  have hgf := squeeze_zero (fun n => (hbound n).1) (fun n => (hbound n).2) ht
  have hgf' : Tendsto (fun n => g n - f n) atTop (𝓝 0) := hgf
  have hg : Tendsto g atTop (𝓝 m) := hm
  simpa only [sub_zero, sub_sub_cancel] using hg.sub hgf'

/-- Conditional form of Lemma 13.1. The inputs separate the geometric
construction of the transversal from the Hessian and compactness arguments.
The lifts are needed only for the finitely many differences of eigenprojections. -/
theorem face_of_hessian (hd : 0 < d) (ε : ℕ → ℝ)
    (hp : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    (A : ℕ → Data d) (M : Data d)
    (hzero : ∀ n i, ∑ j, A n i j = 0) (ht : ∀ n, Transfers (A n))
    (c : ℝ) (hc : 0 < c) (H T : ℕ → V →ₗ[ℝ] V) (S : ℕ → V →ₗ[ℝ] Y)
    (hH : ∀ n, (H n).IsSymmetric)
    (hcoerce : ∀ n z, c * ‖z‖ ^ 2 ≤ ⟪H n z, z⟫)
    (hpert : ∀ n z, H n z = (S n).adjoint (S n z) + ε n • T n z)
    (hlifts : ∀ i j, ∃ (y : ℕ → Y) (v w : ℕ → V) (D : ℝ),
      (∀ n, S n (v n) = y n) ∧ (∀ n, H n (w n) = (S n).adjoint (y n)) ∧
      (∀ n, ‖T n (v n)‖ ^ 2 ≤ D) ∧
      (∀ n, ‖y n‖ ^ 2 = contrast (centered d) i j) ∧
      (∀ n, ⟪y n, S n (w n)⟫ = contrast (A n) i j) ∧
      Tendsto (fun n => ⟪T n (v n), v n⟫) atTop (𝓝 (contrast M i j))) :
    FaceTransfers M := by
  refine transfer_of_contrasts hd ε hp hε A M hzero ?_ ht
  intro i j
  obtain ⟨y,v,w,D,hv,hw,hb,hy,ha,hm⟩ := hlifts i j
  simpa only [hy,ha] using
    variation_limit ε hp hε c D hc H T S y v w hH hcoerce hpert hv hw hb _ hm

end Variation
end SynchronousBinary.Tsirelson.Response
