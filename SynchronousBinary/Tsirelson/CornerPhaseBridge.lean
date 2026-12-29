import SynchronousBinary.Tsirelson.CornerPhaseData
import SynchronousBinary.Tsirelson.CornerPhaseTracial
import SynchronousBinary.Tsirelson.EmbeddingExperiment

/-! §§11.3–12.2. Exact bridge from the transferred threshold score to the
moving smooth energy, the periodic wave and a constant common to all
competitors. The uniform error is at most κβδ³/6. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response
open SmoothTrace Threshold TracialUltrapower
open scoped ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (cyc : ∀ a b, τ (a*b) = τ (b*a)) (h1 : τ 1 = 1)

include h1 in
private theorem penalty_approx {n : ℕ} (X : A) (hx : IsSelfAdjoint X)
    (a c c₀ e : ℝ) (he : 0 ≤ e) (y : Fin n → ℝ) (f w : ℝ → ℝ)
    (hf : Continuous f) (hw : Continuous w)
    (h : ∀ x ∈ spectrum ℝ X,
      |-a * (∑ k, (x-y k)⁺) - (c*x + f x + w x + c₀)| ≤ e) :
    |penalty τ X a y - (c*(τ X).re + (τ (cfc f X)).re + (τ (cfc w X)).re + c₀)| ≤ e := by
  let F : Fin n → ℝ → ℝ := fun k x => (x-y k)⁺
  let J (x : ℝ) := c*x + f x + w x + c₀
  have hF : Continuous (∑ k, F k) := by
    rw [show (∑ k, F k) = (fun x => ∑ k, (x-y k)⁺) by ext x; simp [F]]
    fun_prop
  have hJ : Continuous J := by unfold J;fun_prop
  have hb : ‖cfc (fun x : ℝ => -a * (∑ k, F k) x - J x) X‖ ≤ e := by
    apply norm_cfc_le he
    intro x hx'
    rw [Real.norm_eq_abs,Finset.sum_apply]
    exact h x hx'
  have ht := (Complex.abs_re_le_norm _).trans
    ((norm_trace_le_traceTwoNorm τ h1 _).trans ((traceTwoNorm_le τ h1 _).trans hb))
  change |realTr τ _| ≤ e at ht
  rw [cfc_sub (fun x => -a * (∑ k, F k) x) J X (by fun_prop) hJ.continuousOn,
    cfc_const_mul (-a) _ X hF.continuousOn,cfc_sum_univ F X (by intro k;unfold F;fun_prop)] at ht
  have hJ' : cfc J X = c • X + cfc f X + cfc w X + c₀ • (1:A) := by
    unfold J
    rw [cfc_add_const c₀ (fun x => c*x + f x + w x) X (by fun_prop) hx,
      Algebra.algebraMap_eq_smul_one,
      cfc_add X (fun x => c*x + f x) w (by fun_prop) hw.continuousOn,
      cfc_add X (fun x => c*x) f (by fun_prop) hf.continuousOn,cfc_const_mul_id _ _ hx]
  have hone : realTr τ 1 = 1 := by change (τ 1).re = 1;rw [h1,Complex.one_re]
  simp only [hJ',map_sub,map_smul,map_add,map_sum,hone,smul_eq_mul,mul_one] at ht
  simp only [penalty,shifted_positive_eq X hx]
  exact ht

include cyc in
omit [StarOrderedRing A] in
private theorem triangular_score (C : Fin 4 → Fin 4 → ℝ) (hC : ∀ i j, C i j = C j i)
    (P : Fin 4 → A) (hp : ∀ i, IsStarProjection (P i)) :
    2*(∑ j, ∑ i ∈ Finset.Iio j, C i j * (τ (P i * P j)).re) =
      (∑ i, ∑ j, (if i=j then 0 else C i j - 1) * (τ (P i * P j)).re) +
      (τ ((∑ i, P i)*(∑ i, P i))).re - (τ (∑ i, P i)).re := by
  let F (i j : Fin 4) := if i < j then C i j * (τ (P i * P j)).re else 0
  have ht : (∑ j, ∑ i ∈ Finset.Iio j, C i j * (τ (P i * P j)).re) =
      ∑ j, ∑ i, F i j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show Finset.Iio j = Finset.univ.filter (fun i => i < j) by ext; simp,Finset.sum_filter]
  have h (i j : Fin 4) :
      F i j + F j i = (if i=j then 0 else C i j - 1) * (τ (P i * P j)).re +
        (τ (P i * P j)).re - (if i=j then (τ (P i)).re else 0) := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp only [F,if_pos h,if_neg h.not_gt,if_neg h.ne]
      ring
    · simp [F,(hp i).isIdempotentElem.eq]
    · simp only [F,if_pos h,if_neg h.not_gt,if_neg h.ne',hC j i,cyc (P j) (P i)]
      ring
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => h i j))
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,if_true] at he
  rw [Finset.sum_comm (f := F),Finset.sum_comm (f := fun i j => (τ (P i * P j)).re)] at he
  rw [ht,two_mul]
  simp only [Finset.sum_mul,Finset.mul_sum,map_sum,Complex.re_sum]
  exact he

include cyc h1 in
omit [StarOrderedRing A] in
private theorem base_energy (D : GlobalCritical.Data) (C : Fin 4 → Fin 4 → ℝ)
    (hC : ∀ i j, C i j = C j i) (hc : D.c = fun i j => if i=j then 0 else C i j - 1)
    (hb : D.b = 0) (u : ℝ) (P : Fin 4 → A) (hp : ∀ i, IsStarProjection (P i)) :
    baseScore τ C (fun _ => u) P =
      D.energy τ P + (D.z-1/2+u)*(τ (∑ i, P i)).re - D.z^2/2 -
        (τ (cfc D.f (∑ i, P i))).re := by
  have htri := triangular_score τ cyc C hC P hp
  have hr (S : A) : (τ ((S-D.z • 1)*(S-D.z • 1))).re =
      (τ (S*S)).re - 2*D.z*(τ S).re + D.z^2 := by
    simp only [sub_mul,mul_sub,mul_smul_comm,smul_mul_assoc,one_mul,mul_one,map_sub,
      Complex.sub_re,GlobalCritical.Data.real_smul,h1,Complex.one_re]
    ring
  rw [baseScore,← Finset.mul_sum,←Complex.re_sum,←map_sum,
    GlobalCritical.Data.energy,GlobalCritical.Data.residual,hr,GlobalCritical.Data.quad,hc,hb]
  simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero]
  linarith only [htri]

include h1 in
private theorem curved_penalty (α : ℝ) (r : Fin 4 → ℝ) (ε : ℝ) {z κ β U μ δ : ℝ}
    (hz : z = κ*U+1/2) (hu : 2 ≤ U) (hm : μ ∈ Set.Icc (0:ℝ) 1)
    (hb : β ∈ Set.Ioc (0:ℝ) (1/32)) (hk : 0 < κ) (hd : δ ∈ Set.Ioc (0:ℝ) 1)
    (X : A) (hx : IsSelfAdjoint X) (hs : spectrum ℝ X ⊆ Interval) :
    let q := curvedObjective α r ε κ β U μ δ hk hd.1
    let D := curvedData z α r ε κ β U μ δ
    |penalty τ X q.a q.y -
      ((-(z-1/2+κ*δ*(curve U μ β 0-1)))*(τ X).re + (τ (cfc D.f X)).re +
        (τ (cfc (clippedWave U μ β κ δ) X)).re + (curvedConstant z κ β U μ δ + z^2/2))| ≤
      κ*β*δ^3/6 := by
  intro q D
  have hf : Continuous D.f := by
    change Continuous (perturbation κ μ β (κ*δ*(curve U μ β 0 - 1/2)))
    unfold perturbation primitive core G rad
    fun_prop
  have hd' := hd.1
  have hb' := hb.1
  apply penalty_approx τ h1 X hx _ _ _ _ (by positivity) q.y _ _ hf
    (clippedWave_continuous U hm hb hk hd)
  intro x hx'
  have h := euler_uniform hu hm.1 hm.2 hb.1 hb.2 hd.1 (hs hx').1 (hs hx').2
  dsimp only at h
  rw [integral_decomposition,← Fin.sum_univ_eq_sum_range
    (fun k => (x - curve U μ β ((k+1:ℝ)*δ))⁺)] at h
  have hh := mul_le_mul_of_nonneg_left h (abs_nonneg (-κ))
  rw [←abs_mul,abs_neg,abs_of_pos hk] at hh
  refine le_trans (le_of_eq ?_) (hh.trans_eq ?_)
  · apply congrArg abs
    rw [clippedWave_eq (hs hx')]
    simp only [q,curvedObjective,D,curvedData,curvedConstant,cornerWave,bern,bernoulli,
      perturbation,hz]
    ring
  · ring

include cyc h1 in
theorem curved_bridge (α : ℝ) (r : Fin 4 → ℝ) (ε : ℝ) {z κ β U μ δ : ℝ}
    (hz : z = κ*U+1/2) (hu : 2 ≤ U) (hm : μ ∈ Set.Icc (0:ℝ) 1)
    (hb : β ∈ Set.Ioc (0:ℝ) (1/32)) (hk : 0 < κ) (hd : δ ∈ Set.Ioc (0:ℝ) 1)
    (P : Fin 4 → A) (hp : ∀ i, IsStarProjection (P i)) :
    let q := curvedObjective α r ε κ β U μ δ hk hd.1
    |thresholdScore τ q.C q.b q.a q.y P -
      ((curvedData z α r ε κ β U μ δ).energy τ P +
        (τ (cfc (clippedWave U μ β κ δ) (∑ i, P i))).re + curvedConstant z κ β U μ δ)| ≤
      κ*β*δ^3/6 := by
  intro q
  let D := curvedData z α r ε κ β U μ δ
  have hbase := base_energy τ cyc h1 D q.C
    (curved_coeff_symm α r κ β _ δ) rfl rfl (κ*δ*(curve U μ β 0-1)) P hp
  have hp' := curved_penalty τ h1 α r ε hz hu hm hb hk hd (∑ i, P i)
    (GlobalCritical.Data.sum_sa hp) (GlobalCritical.Data.sum_spectrum hp)
  dsimp only at hp'
  apply le_trans (le_of_eq _) hp'
  apply congrArg abs
  rw [thresholdScore,show q.b = fun _ => κ*δ*(curve U μ β 0 - 1) from rfl,hbase]
  rw [show D.z = z from rfl]
  unfold D q
  ring

end SynchronousBinary.Tsirelson.Response
