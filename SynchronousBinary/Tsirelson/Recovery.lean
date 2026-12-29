import SynchronousBinary.Tsirelson.RecoveryLimits
import SynchronousBinary.Tsirelson.RecoveryCauchy
import SynchronousBinary.Tsirelson.RecoveryOverlap

/-! Proposition 6.1, from the first limit (6.4) through the singular
second limit to recovery of every pairing. We work with compact sets of
matrix-approximable moments, avoiding iterated ultraproducts in this step. -/
noncomputable section
namespace SynchronousBinary.Tsirelson
open Filter Topology
open scoped ComplexOrder
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Recovery
variable {m : ℕ}

/-- The singular row equations pass to the limit only after identifying
the copies to little-o accuracy. -/
theorem rows_limit {δ : ℕ → ℝ} {L : ℕ → Moments (Index m)} {F : Moments (Index m)}
    (hd : Tendsto δ atTop (𝓝 0)) (hL : Tendsto L atTop (𝓝 F))
    (hr : ∀ n, Rows (δ n) (L n))
    (he : ∀ u v : Index m, u.1 = v.1 →
      Tendsto (fun n => L n u v / δ n) atTop (𝓝 0)) :
    Rows 0 F := by
  intro u
  have hterm (v : Index m) :
      Tendsto (fun n => ((gap 1 u v)⁻¹ + (gap (δ n) u v)⁻¹) * L n u v)
        atTop (𝓝 (((gap 1 u v)⁻¹ + (gap 0 u v)⁻¹) * F u v)) := by
    have hF := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hL u) v
    by_cases e : u.1 = v.1
    · simp only [add_mul,gap,e,sub_self,zero_add,zero_mul,inv_zero,add_zero]
      have h := (hF.const_mul ((1 * (offset u.2 - offset v.2))⁻¹)).add
        ((he u v e).const_mul (offset u.2 - offset v.2)⁻¹)
      rw [mul_zero,add_zero] at h
      refine h.congr' (Eventually.of_forall fun n => ?_)
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    · have ht : Tendsto (fun n => gap (δ n) u v) atTop (𝓝 (gap 0 u v)) :=
        tendsto_const_nhds.add (hd.mul_const _)
      exact (tendsto_const_nhds.add (ht.inv₀ (gap_zero_ne u v e))).mul hF
  have h := tendsto_finsetSum Finset.univ fun v _ => hterm v
  exact tendsto_nhds_unique (h.congr' (Eventually.of_forall fun n => hr n u)) tendsto_const_nhds

/-- Apply the Cauchy-column independence result to each block row. -/
theorem rows_unique [NeZero m] {F : Moments (Index m)}
    (h : Replicated F) (hd : ∀ u v : Index m, u.1 = v.1 → F u v = 0)
    (hr : Rows 0 F) : F = 0 := by
  funext ⟨i,k⟩ ⟨j,l⟩
  let D (j : Fin m) := F (i,0) (j,0)
  let C : ℝ := -(∑ j : Fin m, ∑ _ : Fin m, ((i.val:ℝ) - j.val)⁻¹ * D j)
  have hrow (r : Fin m) :
      (∑ j : Fin m, ∑ t : Fin m, (((i.val:ℝ) - j.val + (offset r - offset t))⁻¹ * D j)) = C := by
    unfold C
    apply eq_neg_of_add_eq_zero_left
    rw [← hr (i,r),Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [gap,one_mul,zero_mul,add_zero,add_mul,D,h i b r c 0 0]
  rw [h i j k l 0 0]
  exact recover_cauchy offset offset_mono offset_pos offset_le i D (hd (i,0) (i,0) rfl) C hrow j

/-- The output of comparing the two perturbed spectral laws in (6.4).
Only the diagonal and one weighted sum per row have been recovered. -/
def FirstLimit (M : Moments (Fin m)) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/2 → ∃ N : Moments (Index m),
    MatrixPOVMApproximable N ∧ (∀ u, (N - copies M) u u = 0) ∧ Rows δ (N - copies M)

/-- Equations (6.4) for a sequence of spectral grids imply
approximability of the original, unreplicated POVM moments. -/
theorem recover_pairings [NeZero m] (M : Moments (Fin m))
    (hs : ∀ i j, M i j = M j i) (ht : ∑ i, ∑ j, M i j = 1)
    (h : FirstLimit M) : MatrixPOVMApproximable M := by
  let δ (n : ℕ) := (1/((n : ℝ)+1))/3
  have hp (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have hl (n : ℕ) : δ n < 1/2 := by
    have he : 1/((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    unfold δ
    linarith
  have hd : Tendsto δ atTop (𝓝 0) := by
    simpa only [zero_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 3
  choose N hn hdiag hrow using fun n => h (δ n) (hp n) (hl n)
  obtain ⟨P,hP,φ,hφ,hlim⟩ := matrixPOVMApproximable_isCompact.tendsto_subseq
    (x := N) hn
  let L (n : ℕ) := N (φ n) - copies M
  let F := P - copies M
  have hL : Tendsto L atTop (𝓝 F) := hlim.sub tendsto_const_nhds
  have hd' := hd.comp hφ.tendsto_atTop
  have hsym (n) (u v : Index m) : L n u v = L n v u := by
    simp only [L,Pi.sub_apply,copies,hs u.1 v.1,matrixPOVMApproximable_symmetric (hn (φ n)) u v]
  have hsum (n) : ∑ u, ∑ v, L n u v = 0 := by
    simp only [L,Pi.sub_apply, Finset.sum_sub_distrib, mass (hn (φ n)), copies_mass, ht, sub_self]
  have hb (n) : RowBound (L n) := rowBound_of_copies (hn (φ n)) (hdiag (φ n))
  have hspace (n) := spacing_identity (hp (φ n)) ((hl (φ n)).trans (by norm_num : (1:ℝ)/2 < 1))
    (L n) (hsym n) (hdiag (φ n)) (hsum n) (hrow (φ n))
  obtain ⟨block,hzero,ho⟩ := identify_copies hd' (fun n => hp (φ n)) hL hsym hb hspace
  have hf : F = 0 := rows_unique block hzero (rows_limit hd' hL (fun n => hrow (φ n)) ho)
  have he : P = copies M := sub_eq_zero.mp hf
  have hg := collect (M := P) hP
  rwa [he, show (fun i j => ∑ k, ∑ l, copies M (i,k) (j,l)) = M from
    funext fun i => funext fun j => collect_copies M i j] at hg

/-- The precise input from the first perturbation limit, prior to taking δ to zero. -/
def FirstLimitTransfer : Prop :=
  ∀ {m : ℕ} [NeZero m] {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ), τ 1 = 1 → (∀ a b, τ (a*b) = τ (b*a)) →
    ∀ T : Fin m → A, (∀ i, 0 ≤ T i) → ∑ i, T i = 1 →
      FirstLimit (fun i j => (τ (T i*T j)).re)

theorem povm_transfer_of_first_limit (H : FirstLimitTransfer) : POVMTransfer := by
  intro m _ A _ _ _ τ hn ht T hp hs
  refine recover_pairings _ (fun i j => congrArg Complex.re (ht (T i) (T j))) ?_
    (H τ hn ht T hp hs)
  simp only [tracial_effect_row_sum τ T hs, ← Complex.re_sum, ← map_sum, hs, hn, Complex.one_re]

end Recovery

theorem all_E_of_first_limit (H : Recovery.FirstLimitTransfer) (h : ℕ) (hh : 0 < h) : E h :=
  all_E_of_povm_transfer (Recovery.povm_transfer_of_first_limit H) h hh

end SynchronousBinary.Tsirelson
