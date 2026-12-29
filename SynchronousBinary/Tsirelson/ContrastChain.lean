import SynchronousBinary.Tsirelson.ContrastAnchor
import SynchronousBinary.Tsirelson.ResponseSpectral
import SynchronousBinary.Tsirelson.BandPolar
import SynchronousBinary.Tsirelson.BandInterface
import SynchronousBinary.Tsirelson.EmbeddingResponse

/-! Lemma 13.1 in the case-II block, deduced from the simple-spectrum
moving projection comparison of Theorem 12.1. The right hand side of
(13.3) is evaluated on the physical section, and the scalar shift in
the Hessian is absorbed by the arbitrary linear coefficients. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Phys
open Band Matrix Filter Topology
open scoped Matrix.Norms.Frobenius
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {d n : ℕ}

private def shifted (M : Data d) (b : ℝ) : Data d :=
  fun i j => M i j + if i = j then b else 0

private theorem eliminate_shift {M : Data d} {b : ℝ}
    (h : Restricted.FaceTransfers (shifted M b)) : Restricted.FaceTransfers M := by
  intro η l m hm src
  obtain ⟨p,hp,hs,hq⟩ := h η (fun i => l i - b) m hm src
  have eq (u : Data d) : quad (shifted M b) u + lin (fun i => l i - b) u =
      quad M u + lin l u := by
    simp only [quad,lin,shifted,add_mul,sub_mul,ite_mul,zero_mul,
      Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    ring
  exact ⟨p,hp,hs,by rwa [eq,eq] at hq⟩

private theorem eliminate_shift_limit (hd : 0 < d) (ε : ℕ → ℝ) (hp : ∀ n, 0 < ε n)
    (he : Tendsto ε atTop (𝓝 0)) (A : ℕ → Data d) (M : Data d) (b : ℝ)
    (hzero : ∀ n i, ∑ j, A n i j = 0)
    (hl : ∀ i j, Tendsto (fun n =>
      (contrast (centered d) i j - contrast (A n) i j) / ε n)
        atTop (𝓝 (contrast M i j + b * (2 - 2 * (if i = j then 1 else 0)))))
    (ht : ∀ᶠ n in atTop, Restricted.Transfers (A n)) : Restricted.FaceTransfers M := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ht
  refine eliminate_shift (b := b) (Restricted.transfer_of_contrasts hd
    (fun k => ε (k+N)) (fun _ => hp _) (he.comp (tendsto_add_atTop_nat N))
    (fun k => A (k+N)) _ (fun _ => hzero _) ?_ (fun k => hN _ (Nat.le_add_left N k)))
  intro i j
  have heq : contrast (shifted M b) i j =
      contrast M i j + b * (2 - 2 * (if i = j then 1 else 0)) := by
    by_cases hij : i = j <;> simp [contrast,shifted,hij] <;> ring
  rw [heq]
  exact (hl i j).comp (tendsto_add_atTop_nat N)

variable {L : Fin 4 → V (2*n+1) → Mat (2*n+1)}

/-- The §12 simple-spectrum transfer along null sequences of positive
perturbations for the actual coefficient curve of Lemma 11.3. -/
def AnchorTransfers : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ L, Section n L →
  ∀ (α : ℝ) (r : Fin 4 → ℝ), (∀ i, 0 < r i) → r 0 ≠ r 1 →
  ∀ (ε : ℕ → ℝ) (a : ℕ → V (2*n+1)), (∀ k, 0 < ε k) → Tendsto ε atTop (𝓝 0) →
  Tendsto a atTop (𝓝 0) →
  (∀ k, a k = -(ε k • grad (score (perturbation α r (ε k)) L) (a k))) →
  ∀ (v : ℕ → Family (2*n+1)) (e : ℕ → Fin (2*n+1) → ℝ), (∀ k, Function.Injective (e k)) →
  ∀ hv : ∀ k, OrthoRows (v k), (∀ k i, Eig (a k).val (e k i) (v k i)) →
  ∀ᶠ k in atTop, Restricted.Transfers
    (response (1 + ε k • hess (score (perturbation α r (ε k)) L) (a k)) (eigVec (v k) (hv k)))

private theorem Section.evaluate (h : Section n L) (c : Edges)
    (v : Family (2*n+1)) (hv : OrthoRows v) (e : Fin (2*n+1) → ℝ)
    (he : ∀ i, Eig (KPhys n c) (e i) (v i)) (i j : Fin (2*n+1)) :
    let D := eigVec v hv i - eigVec v hv j
    dual _ (hess (score c L) 0 D) D =
      mPhys n c (vecMulVec (v i) (v i) - vecMulVec (v j) (v j)) +
        meanCross c * (2 - 2 * (if i = j then 1 else 0)) := by
  let D := eigVec v hv i - eigVec v hv j
  have hd : D.val = vecMulVec (v i) (v i) - vecMulVec (v j) (v j) := by
    simp only [D, Submodule.coe_sub,eigVec_val,sub_sub_sub_cancel_right]
  have hk : KPhys n c * D.val = D.val * KPhys n c := by
    rw [hd,mul_sub,sub_mul,Eig_commute (KPhys_symm n c) (he i),
      Eig_commute (KPhys_symm n c) (he j)]
  dsimp only
  rw [h.hess_score c D hk,hd,trace_rank_diff hv]

private theorem Section.grad_converges (h : Section n L) {C : ℕ → Edges} {c : Edges}
    {a : ℕ → V (2*n+1)} (hc : Tendsto C atTop (𝓝 c)) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun k => (grad (score (C k) L) (a k)).val) atTop (𝓝 (KZero n c)) := by
  have ht := (h.joint_grad c).continuousAt.tendsto.comp (hc.prodMk_nhds ha)
  have h₁ : Tendsto (fun k => grad (score (C k) L) (a k)) atTop (𝓝 (grad (score c L) 0)) := ht
  have h₂ := ((space (2*n+1)).subtypeL.continuous.tendsto (grad (score c L) 0)).comp h₁
  rw [←h.grad_score c]
  exact h₂

private theorem Section.hess_converges (h : Section n L) {C : ℕ → Edges} {c : Edges}
    {a : ℕ → V (2*n+1)} (hc : Tendsto C atTop (𝓝 c)) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun k => hess (score (C k) L) (a k)) atTop (𝓝 (hess (score c L) 0)) := by
  have ht := (h.joint_hess c).continuousAt.tendsto.comp (hc.prodMk_nhds ha)
  exact ht

theorem chain_of_anchors (h : AnchorTransfers) :
    Band.ChainResponse (fun _ => Restricted.FaceTransfers) := by
  intro n hn z hz hp v e hi ho he
  obtain ⟨L,hs⟩ := Section.nonempty n
  let r := ![z.r₁,z.r₂,z.r₃,z.r₄]
  have hr : r 0 ≠ r 1 := hz
  have hrp : ∀ i, 0 < r i := by
    intro i
    fin_cases i
    · exact hp.1
    · exact hp.2.1
    · exact hp.2.2.1
    · exact hp.2.2.2
  let c := cPhys z.r₁ z.r₂ z.r₃ z.r₄ z.α
  obtain ⟨ε,a,hp',hε,ha,hstat⟩ := hs.anchor_sequence z.α hr
  let C := fun k => perturbation z.α r (ε k)
  have hc : Tendsto C atTop (𝓝 c) := by
    have h₀ : c = perturbation z.α r 0 := funext fun i => funext fun j =>
      (perturbation_zero z.α hr i j).symm
    rw [h₀]
    exact (perturbation_continuous z.α hr).tendsto.comp hε
  let G := fun k => grad (score (C k) L) (a k)
  have hg := hs.grad_converges hc ha
  obtain ⟨φ,hφ,w,s,hw,hinj,ho',he'⟩ :=
    anchor_subseq (KPhys n c) v e hi ho he ε hp' a G hstat
      (trace (KPhys n c) / Rigid.size n) hg
  let H := fun k => hess (score (C k) L) (a k)
  have hh := hs.hess_converges hc ha
  have hε' := hε.comp hφ.tendsto_atTop
  have ht := h n hn L hs z.α r hrp hr (ε ∘ φ) (a ∘ φ) (fun _ => hp' _) hε'
    (ha.comp hφ.tendsto_atTop) (fun _ => hstat _) w s hinj ho' he'
  refine ⟨z.form n v,?_,z.contrast_form n v⟩
  have hd : 0 < 2*n+1 := by omega
  refine eliminate_shift_limit hd (ε ∘ φ) (fun _ => hp' _) hε'
    (fun k => response (1 + ε (φ k) • H (φ k)) (eigVec (w k) (ho' k)))
    _ (meanCross c) (fun k => response_zero hd _ _ _) ?_ ht
  intro i j
  rw [z.contrast_form n v i j]
  have hh' := response_limit hd (ε ∘ φ) (fun _ => hp' _) hε'
    (score c L) (hs.analytic_score c) (H ∘ φ) (hh.comp hφ.tendsto_atTop) w ho' v ho hw i j
  dsimp only at hh'
  rw [hs.evaluate c v ho e he i j] at hh'
  exact hh'

end SynchronousBinary.Tsirelson.Response.Phys

