import SynchronousBinary.Tsirelson.ResponseDaggerSection

/-! The quadratic version of (13.3) for every real zero-sum vector,
with the Moore–Penrose formula on the original projection tangent space. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Phys
open Matrix Band Filter Topology
open scoped Matrix.Norms.Frobenius
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n d : ℕ}

def diagonalProbe (v : Family d) (hv : OrthoRows v) (y : Fin d → ℝ) :=
  ∑ i, y i • eigVec v hv i

def evaluate (A : Data d) (y : Fin d → ℝ) := ∑ i, ∑ j, y i * (y j * A i j)

theorem evaluate_response (H : V d →L[ℝ] V d) (v : Family d)
    (hv : OrthoRows v) (y : Fin d → ℝ) :
    evaluate (response H (eigVec v hv)) y =
      dual d (diagonalProbe v hv y) (Ring.inverse H (diagonalProbe v hv y)) := by
  simp only [evaluate,response,diagonalProbe,map_sum,map_smul,_root_.sum_apply,
    _root_.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem probe_norm (v : Family d) (hv : OrthoRows v) (y : Fin d → ℝ)
    (hy : ∑ i, y i = 0) : dual d (diagonalProbe v hv y) (diagonalProbe v hv y) = ∑ i, y i^2 := by
  simp only [diagonalProbe,map_sum,map_smul,_root_.sum_apply,
    _root_.smul_apply,smul_eq_mul,eigVec_gram]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [centered,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hy,sq]

theorem probe_val (v : Family d) (hv : OrthoRows v) (y : Fin d → ℝ)
    (hy : ∑ i, y i = 0) :
    (diagonalProbe v hv y).val = ∑ i, y i • vecMulVec (v i) (v i) := by
  simp only [diagonalProbe,Submodule.coe_sum,Submodule.coe_smul_of_tower,eigVec_val,smul_sub,
    Finset.sum_sub_distrib,←Finset.sum_smul,hy,zero_smul,sub_zero]

theorem evaluate_limit (ε : ℕ → ℝ) (hp : ∀ k, 0 < ε k)
    (ht : Tendsto ε atTop (𝓝 0)) (H : ℕ → V d →L[ℝ] V d)
    {H₀ : V d →L[ℝ] V d} (hH : Tendsto H atTop (𝓝 H₀))
    (v : ℕ → Family d) (hv : ∀ k, OrthoRows (v k)) (w : Family d)
    (hw : OrthoRows w) (hl : Tendsto v atTop (𝓝 w))
    (A : ℕ → Data d) (ha : ∀ᶠ k in atTop, A k = response (1 + ε k • H k) (eigVec (v k) (hv k)))
    (y : Fin d → ℝ) (hy : ∑ i, y i = 0) :
    Tendsto (fun k => ((∑ i, y i^2) - evaluate (A k) y) / ε k) atTop
      (𝓝 (dual d (H₀ (diagonalProbe w hw y)) (diagonalProbe w hw y))) := by
  have hg : Tendsto (fun k => diagonalProbe (v k) (hv k) y) atTop
      (𝓝 (diagonalProbe w hw y)) :=
    tendsto_finsetSum _ fun i _ => (eigVec_tendsto v hv w hw hl i).const_smul (y i)
  obtain ⟨hu,hr⟩ := inverse_near_id ε ht H hH
  have hh := tending_apply (((dual d).continuous.tendsto _).comp hg)
    (tending_apply hH (tending_apply hr hg))
  rw [dual_swap]
  apply hh.congr'
  filter_upwards [ha,hu] with k hk hk'
  rw [hk,evaluate_response,←probe_norm (v k) (hv k) y hy,
    inverse_increment _ _ (hp k) _ hk']
  rfl

theorem Section.dagger_limit {L : Fin 4 → V (2*n+1) → Mat (2*n+1)} (h : Section n L)
    (ε : ℕ → ℝ) (hp : ∀ k, 0 < ε k) (ht : Tendsto ε atTop (𝓝 0))
    (C : ℕ → Edges) {c : Edges} (hc : Tendsto C atTop (𝓝 c))
    (hs : ∀ k i j, C k i j = C k j i)
    (x : ℕ → V (2*n+1)) (hx : Tendsto x atTop (𝓝 0))
    (heq : ∀ k, x k + grad (score (ε k • C k) L) (x k) = 0)
    (z : ℝ) (v : ℕ → Family (2*n+1)) (hv : ∀ k, OrthoRows (v k))
    (he : ∀ k, ∃ e : Fin (2*n+1) → ℝ, ∀ i, Eig (SmoothTrace.anchor z (x k)) (e i) (v k i))
    (w : Family (2*n+1)) (hw : OrthoRows w) (hl : Tendsto v atTop (𝓝 w))
    (f : Fin (2*n+1) → ℝ) (hf : ∀ i, Eig (KPhys n c) (f i) (w i))
    (y : Fin (2*n+1) → ℝ) (hy : ∑ i, y i = 0) :
    let X := ∑ i, y i • vecMulVec (w i) (w i)
    let A := fun k => physicalDagger (ε k • C k) (projection L (x k)) z (v k)
    Tendsto (fun k => ((∑ i, y i^2) - evaluate (A k) y) / ε k) atTop
      (𝓝 (mPhys n c X + meanCross c * trace (X * X))) := by
  have hC : Tendsto (fun k => ε k • C k) atTop (𝓝 0) := by simpa using! ht.smul hc
  have hH := (h.joint_hess c).continuousAt.tendsto.comp (hc.prodMk_nhds hx)
  let H := fun k => hess (score (C k) L) (x k)
  let A := fun k => physicalDagger (ε k • C k) (projection L (x k)) z (v k)
  have hA : ∀ᶠ k in atTop, A k = response (1 + ε k • H k) (eigVec (v k) (hv k)) := by
    filter_upwards [(hC.prodMk_nhds hx).eventually h.response_dagger] with k hk
    obtain ⟨e,he'⟩ := he k
    have hs' : ∀ i j, (ε k • C k) i j = (ε k • C k) j i := by
      intro i j
      simp only [Pi.smul_apply,hs k i j]
    have hd := hk hs' (heq k) z (v k) (hv k) e he'
    simpa only [A,H,Function.comp_apply,score_smul,hess_smul,Pi.smul_apply] using! hd.symm
  let D := diagonalProbe w hw y
  have hK : KPhys n c * D.val = D.val * KPhys n c := by
    rw [show D.val = _ from probe_val w hw y hy,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm,smul_mul_assoc,Eig_commute (KPhys_symm n c) (hf i)]
  have ha := evaluate_limit ε hp ht H (H₀ := hess (score c L) 0) hH v hv w hw hl A hA y hy
  rw [h.hess_score c D hK,show D.val = _ from probe_val w hw y hy] at ha
  exact ha

end SynchronousBinary.Tsirelson.Response.Phys
