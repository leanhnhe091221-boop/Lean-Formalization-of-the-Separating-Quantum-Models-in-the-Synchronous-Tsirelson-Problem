import SynchronousBinary.Tsirelson.ContrastChain
import SynchronousBinary.Tsirelson.EmbeddingExperiment
import SynchronousBinary.Tsirelson.ResponseMoving

/-! Physical eigenvalues used in the phase selection and reduction of the
simple-spectrum transfer to the moving comparison of §12.2. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Phys
open Matrix Band Filter Topology
open scoped Matrix.Norms.Frobenius
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n d : ℕ}

/-- The unperturbed sum in an odd physical block. -/
def level (n : ℕ) : ℝ := 2 + 2 / Rigid.size n

theorem level_gt (n : ℕ) : 2 < level n :=
  lt_add_of_pos_right _ (div_pos (by norm_num) (Rigid.size_pos n))

theorem level_le (hn : 1 ≤ n) : level n ≤ 3 := by
  have hi : (2:ℝ) ≤ Rigid.size n := by
    unfold Rigid.size
    exact_mod_cast (show 2 ≤ 2*n+1 by omega)
  unfold level
  linarith only [(div_le_one (Rigid.size_pos n)).mpr hi]

theorem abs_eig_le {A : Mat d} {s : ℝ} {v : Family d} (hv : OrthoRows v)
    (i : Fin d) (he : Eig A s (v i)) : |s| ≤ ‖A‖ := by
  let X := vecMulVec (v i) (v i)
  have hx : X ≠ 0 := by
    intro h
    have h' : trace X = 1 := row_trace v hv i
    simp [h] at h'
  have h : A *ᵥ v i = s • v i := funext he
  have hh : A * X = s • X := by
    unfold X
    rw [mul_vecMulVec,h]
    ext j k
    simp [vecMulVec_apply,mul_assoc]
  have hle := norm_mul_le A X
  rw [hh,norm_smul,Real.norm_eq_abs] at hle
  exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hx)

theorem anchor_spectrum (hn : 1 ≤ n)
    (x : V (2*n+1)) (hx : ‖x.val‖ < 1)
    (v : Family (2*n+1)) (e : Fin (2*n+1) → ℝ)
    (hi : Function.Injective e) (ho : OrthoRows v) (he : ∀ i, Eig x.val (e i) (v i)) :
    ∃ s : Fin (2*n+1) → ℝ, (∀ i, s i ∈ Set.Ioo (0:ℝ) 4) ∧
      Function.Injective s ∧ (∀ i, Eig (SmoothTrace.anchor (level n) x) (s i) (v i)) := by
  refine ⟨fun i => level n + 1/2 * e i,?_,?_,?_⟩
  · intro i
    have h := abs_lt.mp ((abs_eig_le ho i (he i)).trans_lt hx)
    constructor <;> linarith [level_gt n,level_le hn]
  · intro i j h
    exact hi (by linarith)
  · intro i
    have h : x.val *ᵥ (v i) = e i • v i := funext (he i)
    have h' : SmoothTrace.anchor (level n) x *ᵥ (v i) =
        (level n + 1/2 * e i) • v i := by
      rw [SmoothTrace.anchor,add_mulVec,smul_mulVec,one_mulVec,smul_mulVec,h,add_smul,mul_smul]
    exact congrFun h'

theorem anchors_of_moving (phys : Threshold.Physical.PhysicalInputFive)
    (h : ∀ (n : ℕ), 1 ≤ n → ∀ L, Section n L →
    ∀ (α : ℝ) (r : Fin 4 → ℝ), (∀ i, 0 < r i) → r 0 ≠ r 1 →
    ∀ᶠ p in (𝓝[>] (0:ℝ)) ×ˢ 𝓝 (0 : V (2*n+1)),
      p.2 = -(p.1 • grad (score (perturbation α r p.1) L) p.2) →
      ∀ (v : Family (2*n+1)) (s : Fin (2*n+1) → ℝ), (∀ i, s i ∈ Set.Ioo (0:ℝ) 4) →
      Function.Injective s → ∀ hv : OrthoRows v,
      (∀ i, Eig (SmoothTrace.anchor (level n) p.2) (s i) (v i)) →
      Moving α r p.1 (Nat.succ_pos _) (response
        (1 + p.1 • hess (score (perturbation α r p.1) L) p.2) (eigVec v hv))) :
    AnchorTransfers := by
  intro n hn L hL α r hp hr ε a hε he ha hs v e hi hv heig
  have he' : Tendsto ε atTop (𝓝[>] (0:ℝ)) := tendsto_nhdsWithin_iff.mpr
    ⟨he, Eventually.of_forall hε⟩
  have ht := he'.prodMk ha
  have hx : ∀ᶠ k in atTop, ‖(a k).val‖ < 1 := by
    have hl := ((space (2*n+1)).subtypeL.continuous.tendsto 0).comp ha
    exact hl.norm.eventually (gt_mem_nhds (by simp))
  filter_upwards [ht.eventually (h n hn L hL α r hp hr),
    he'.eventually (transfers_five phys α hp hr),hx] with k hm hf hk
  obtain ⟨s,hv',hi',hs'⟩ := anchor_spectrum hn (a k) hk (v k) (e k)
    (hi k) (hv k) (heig k)
  exact hf (Nat.succ_pos _) _ (hm (hs k) (v k) s hv' hi' (hv k) hs')

end SynchronousBinary.Tsirelson.Response.Phys

