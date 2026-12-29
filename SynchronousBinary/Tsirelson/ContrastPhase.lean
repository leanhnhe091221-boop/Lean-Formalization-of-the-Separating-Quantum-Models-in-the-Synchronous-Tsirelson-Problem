import SynchronousBinary.Tsirelson.ContrastMoving
import SynchronousBinary.Tsirelson.ResponsePhaseEigen
import SynchronousBinary.Tsirelson.GlobalCriticalGrid

/-! Phase selection with a prescribed projection eigenbasis. The analytic
anchor and all estimates are taken at the same point of the coefficient
curve. The small parameters are selected in the order ε, μ, κ, δ. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Phys
open Band Matrix Filter Topology
open scoped Matrix.Norms.Frobenius
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n d : ℕ} {L : Fin 4 → V (2*n+1) → Mat (2*n+1)}

abbrev TestPoint (d : ℕ) := (Edges × V d) × Family d

def physicalResponse (L : Fin 4 → V d → Mat d) (C : Edges) (x : V d)
    (w : Family d) (hw : OrthoRows w) : Data d :=
  response (1 + hess (score C L) x) (eigVec w hw)

/-- Data that have to be controlled on a neighborhood of the fixed
simple anchor, for a single prescribed accuracy and test. -/
def ComparisonAt (L : Fin 4 → V (2*n+1) → Mat (2*n+1)) (β c : ℝ)
    (C : Edges) (x : V (2*n+1)) (w : Family (2*n+1)) (hw : OrthoRows w)
    (s : Fin (2*n+1) → ℝ) (X : Restricted.Space.{0})
    (Q : Fin (2*n+1) → X.Alg) (l : Fin (2*n+1) → ℝ) (err : ℝ)
    (q : TestPoint (2*n+1)) (κ : ℝ) : Prop :=
  ∀ (α : ℝ) (r : Fin 4 → ℝ) (ε μ δ : ℝ), μ ∈ Set.Icc (0:ℝ) 1 →
  ∀ (hk : 0 < κ), κ ≤ 1 → 2 ≤ (level n-1/2)/κ → ∀ hd : 0 < δ, δ < κ^2 →
  (phaseGrid α r ε β μ κ δ).1 = q.1.1 →
  equation L (level n) β ((q.1.1,κ,μ),q.1.2) = 0 →
  ∀ t : Fin (2*n+1) → ℝ, Function.Injective t → OrthoRows q.2 →
  (∀ i, Eig (SmoothTrace.anchor (level n) q.1.2) (t i) (q.2 i)) →
  (∀ i, t i ∈ Set.Icc (0:ℝ) 4) →
  (∀ i j, i ≠ j → |(t i - t j)⁻¹| ≤ gapCap s) →
  Threshold.PhaseClose (level n) μ β κ δ t (-l) →
  let U := (level n-1/2)/κ
  let D := curvedData (level n) α r ε κ β U μ δ
  let R := projection L q.1.2
  GlobalCritical.Stable n D R c → GlobalCritical.Controlled n D R (2*|κ|) →
  Nonempty (Estimates X (Nat.succ_pos _) Q l (physicalResponse L C x w hw)
    (curvedObjective α r ε κ β U μ δ hk hd) (κ*δ) err)

/-- Local comparison theorem before selecting the phases. -/
def LocalComparisons : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ L, Section n L → ∀ β : ℝ, β ∈ Set.Ioc (0:ℝ) (1/32) →
    ∀ᶠ p in 𝓝 ((0:Edges),(0:V (2*n+1))),
    (∀ i j, p.1 i j = p.1 j i) → p.2 + grad (score p.1 L) p.2 = 0 →
    ∀ c : ℝ, 0 < c →
    ∀ (w : Family (2*n+1)) (hw : OrthoRows w) (s : Fin (2*n+1) → ℝ),
    Function.Injective s → (∀ i, Eig (SmoothTrace.anchor (level n) p.2) (s i) (w i)) →
    ∀ (X : Restricted.Space.{0}) (Q : Fin (2*n+1) → X.Alg),
    (∀ i, IsStarProjection (Q i)) → ∀ l : Fin (2*n+1) → ℝ, ∀ err : ℝ, 0 < err →
    ∃ b : ℝ, 0 < b ∧
    ∀ᶠ q in 𝓝 (p,w), ∀ κ : ℝ, κ < b → ComparisonAt L β c p.1 p.2 w hw s X Q l err q κ

def GoodPoint (L : Fin 4 → V (2*n+1) → Mat (2*n+1)) (β c : ℝ)
    (a : Grid → V (2*n+1)) (p : Grid) : Prop :=
  equation L (level n) β (p,a p) = 0 ∧
  ∀ (α : ℝ) (r : Fin 4 → ℝ) (ε μ κ δ U : ℝ), phaseGrid α r ε β μ κ δ = p →
    μ ∈ Set.Icc (0:ℝ) 1 → 0 < κ → 0 < δ → δ < κ^2 → level n = κ*U + 1/2 →
    let D := curvedData (level n) α r ε κ β U μ δ
    let R := projection L (a p)
    GlobalCritical.Stable n D R c ∧ GlobalCritical.Controlled n D R (2*|κ|)

theorem select_moving (α : ℝ) {r : Fin 4 → ℝ} {ε β c : ℝ}
    (hr : ∀ i, 0 < r i) (he : 0 < ε) (hb : β ∈ Set.Ioc (0:ℝ) (1/32))
    (hc : ∀ κ : ℝ, 0 < κ → ∀ i j, AnalyticAt ℝ
      (fun δ => Threshold.coeff α r κ β (Threshold.scale r ε) δ i j) 0)
    (a : Grid → V (2*n+1)) (x : V (2*n+1))
    (ha : ∀ᶠ μ in 𝓝 (1/2:ℝ),
      AnalyticAt ℝ a (ε • perturbation α r ε,0,μ) ∧ a (ε • perturbation α r ε,0,μ) = x)
    (hg : ∀ᶠ p in 𝓝 (ε • perturbation α r ε,0,(1/2:ℝ)), GoodPoint L β c a p)
    (s : Fin (2*n+1) → ℝ) (w : Family (2*n+1)) (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) 4)
    (hi : Function.Injective s) (ho : OrthoRows w)
    (heig : ∀ i, Eig (SmoothTrace.anchor (level n) x) (s i) (w i))
    (ht : ∀ (X : Restricted.Space.{0}) (Q : Fin (2*n+1) → X.Alg),
      (∀ i, IsStarProjection (Q i)) → ∀ l : Fin (2*n+1) → ℝ, ∀ err : ℝ, 0 < err →
      ∃ b : ℝ, 0 < b ∧ ∀ᶠ q in 𝓝 ((ε • perturbation α r ε,x),w),
        ∀ κ : ℝ, κ < b → ComparisonAt L β c (ε • perturbation α r ε) x w ho s X Q l err q κ) :
    Moving α r ε (Nat.succ_pos _) (physicalResponse L (ε • perturbation α r ε) x w ho) := by
  intro X Q hQ l err herr
  obtain ⟨b,hb',hb''⟩ := ht X Q hQ l err herr
  let P := fun (_ : ℝ) (p : Grid) (y : V (2*n+1)) (_ : Fin (2*n+1) → ℝ)
      (v : Family (2*n+1)) =>
    GoodPoint L β c a p ∧
    ∀ κ : ℝ, κ < b → ComparisonAt L β c (ε • perturbation α r ε) x w ho s X Q l err
      ((p.1,y),v) κ
  have hμ : Tendsto (fun μ : ℝ => (ε • perturbation α r ε,(0:ℝ),μ))
      (𝓝 (1/2:ℝ)) (𝓝 (ε • perturbation α r ε,0,(1/2:ℝ))) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
  have hp : ∀ᶠ μ in 𝓝 (1/2:ℝ), ∀ᶠ z in 𝓝
      ((0:ℝ),(ε • perturbation α r ε,(0:ℝ),μ),x,s,w),
      P z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 := by
    filter_upwards [hμ.eventually hg.eventually_nhds] with μ h
    let z₀ := ((0:ℝ),(ε • perturbation α r ε,(0:ℝ),μ),x,s,w)
    have h₁ := (continuous_snd.fst.tendsto z₀).eventually h
    have h₂ := (((continuous_snd.fst.fst.prodMk continuous_snd.snd.fst).prodMk
      continuous_snd.snd.snd.snd).tendsto z₀).eventually hb''
    exact h₁.and h₂
  obtain ⟨μ,hm,hfreq⟩ := moving_eigenphase α hr he hb (level_gt n) hc a x ha s w hs
    hi ho heig (-l) P hp
  have small : ∀ᶠ κ in 𝓝[>] (0:ℝ), κ < b ∧ κ < 1 :=
    ((gt_mem_nhds hb').and (gt_mem_nhds zero_lt_one)).filter_mono nhdsWithin_le_nhds
  obtain ⟨κ,⟨hk,hu,hδ⟩,hk',hk₁⟩ := (hfreq.and_eventually small).exists
  refine ⟨κ,β,(level n-1/2)/κ,μ,hk,hb.1.le,hb.2,hu,?_⟩
  refine hδ.mono ?_
  rintro δ ⟨hd,hd',t,v,ht',hv,he',hi',hg',hp',⟨hq,hcs⟩,hcmp⟩
  have hz : level n = κ * ((level n-1/2)/κ) + 1/2 := by
    rw [mul_div_cancel₀ _ hk.ne',sub_add_cancel]
  obtain ⟨hstable,hctrl⟩ := hcs α r ε μ κ δ _ rfl hm hk hd hd' hz
  exact ⟨hd,hcmp κ hk' α r ε μ δ hm hk hk₁.le hu hd hd' rfl hq t ht' hv he' hi' hg' hp'
    hstable hctrl⟩

end SynchronousBinary.Tsirelson.Response.Phys

