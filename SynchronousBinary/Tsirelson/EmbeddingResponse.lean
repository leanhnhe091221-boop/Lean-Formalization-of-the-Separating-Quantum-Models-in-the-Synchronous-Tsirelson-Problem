import SynchronousBinary.Tsirelson.FiveReady
import SynchronousBinary.Tsirelson.EmbeddingClusters
import SynchronousBinary.Tsirelson.ResponseContrast
import SynchronousBinary.Tsirelson.Response

/-! §§12–13 in one finite factor with the five-projection property.
The source is restricted throughout, while the output moment matrices
are arbitrary points of the closed matrix moment set. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

namespace SynchronousBinary.Tsirelson.Restricted
open Response Filter Topology
open scoped ComplexOrder RealInnerProductSpace
variable {d : ℕ}

/-- A realization on a factor admitting the restricted affine comparison. -/
def Model (m : Data d) : Prop :=
  ∃ r : NormalTracialRealization m, VonNeumannFactor.IsFactor r.algebra ∧
    Five.Ready (Five.space r)

/-- Transfer of (12.2) for every linear perturbation. -/
def Transfers (A : Data d) : Prop :=
  ∀ (l : Fin d → ℝ) (m : Data d), Model m →
    ∃ p : Data d, MatrixApproximable p ∧
      lin l p - quad A p / 2 ≤ lin l m - quad A m / 2

/-- Model comparison on the scalar face (13.2). -/
def FaceTransfers (M : Data d) : Prop :=
  ∀ (η : ℝ) (l : Fin d → ℝ) (m : Data d), ScalarSum η m → Model m →
    ∃ p : Data d, MatrixApproximable p ∧ ScalarSum η p ∧
      quad M p + lin l p ≤ quad M m + lin l m

theorem FaceTransfers.congr {M N : Data d} (h : FaceTransfers M)
    (hcontrast : ∀ i j, M i i + M j j - 2*M i j = N i i + N j j - 2*N i j) :
    FaceTransfers N := by
  intro η l m hm src
  let a (i : Fin d) := (N i i - M i i)/2
  let b (i : Fin d) := 2*η*a i + l i
  obtain ⟨p,hp,hp',he⟩ := h η b m hm src
  have eq (u : Data d) (hu : ScalarSum η u) :
      quad N u + lin l u = quad M u + lin b u := by
    have hc : quad N u = quad M u + quad (fun i j => a i + a j) u := by
      simp only [quad, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← add_mul]
      exact congrArg (· * u i j) (by unfold a; linarith [hcontrast i j])
    rw [hc, scalar_sum_correction hu, add_assoc]
    simp [lin, b, add_mul, Finset.sum_add_distrib]
  exact ⟨p,hp,hp',by rwa [eq _ hp', eq _ hm]⟩

theorem one_step {η ε : ℝ} {A B : Data d} (l : Fin d → ℝ)
    (ha : ∀ i j, A i j = centered d i j - ε * B i j)
    (ht : Transfers A) {m : Data d} (hm : ScalarSum η m) (src : Model m) :
    ∃ p : Data d, MatrixApproximable p ∧
      loss η p / d + ε * combined l B p ≤ ε * combined l B m := by
  have hD : m ∈ D d := ⟨hm.choose⟩
  have hm0 : loss η m = 0 := (loss_zero_iff η hD).mpr hm
  obtain ⟨p, hmat, he⟩ := ht (fun i => (1 - 2*η/d + ε*l i)/2) m src
  have hi := add_le_add (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
    (le_refl (η^2 / d))
  rw [penalized_identity η ε l A B ha p, penalized_identity η ε l A B ha m,
    hm0, zero_div, zero_add] at hi
  exact ⟨p,hmat,hi⟩

theorem transfer_first_variation (hd : 0 < d)
    (ε : ℕ → ℝ) (hp : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    (A B : ℕ → Data d) (M : Data d)
    (ha : ∀ n i j, A n i j = centered d i j - ε n * B n i j)
    (hb : Tendsto B atTop (𝓝 M)) (ht : ∀ n, Transfers (A n)) :
    FaceTransfers M := by
  intro η l m hm src
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have step (n : ℕ) := one_step l (ha n) (ht n) hm src
  choose p hmat he using step
  have compact : IsCompact {p : Data d | MatrixApproximable p} := matrixApproximable_isCompact
  obtain ⟨q,hq,φ,hφ,hlim⟩ := compact.tendsto_subseq (x := p) hmat
  have adm (u : Data d) (hu : MatrixApproximable u) : u ∈ D d :=
    (binary_commuting_iff u).mp (Cqa_sub_Cqc d ((binary_approx_iff u).mpr hu))
  have hn n := loss_nonneg η (adm (p n) (hmat n))
  have hi n : combined l (B n) (p n) ≤ combined l (B n) m := by
    apply le_of_mul_le_mul_left _ (hp n)
    exact (le_add_of_nonneg_left (div_nonneg (hn n) hd'.le)).trans (he n)
  have hb' := hb.comp hφ.tendsto_atTop
  have hL := combined_limit l hb' hlim
  have hR := combined_limit l hb' (tendsto_const_nhds (x := m))
  refine ⟨q,hq,(loss_zero_iff η (adm q hq)).mp ?_,
    le_of_tendsto_of_tendsto' hL hR (fun n => hi (φ n))⟩
  have lc : Continuous (loss η (d := d)) := by unfold loss; fun_prop
  have hε' := hε.comp hφ.tendsto_atTop
  have hzero := le_of_tendsto_of_tendsto'
    ((((lc.tendsto _).comp hlim).div_const (d:ℝ)).add (hε'.mul hL))
    (hε'.mul hR) (fun n => he (φ n))
  rw [zero_mul, zero_mul, add_zero, div_le_iff₀ hd', zero_mul] at hzero
  exact le_antisymm hzero (loss_nonneg η (adm q hq))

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
end SynchronousBinary.Tsirelson.Restricted
