import SynchronousBinary.Tsirelson.CornerPhaseSmooth
import SynchronousBinary.Tsirelson.CornerPhaseWave

/-! §12.2. Dimension-free trace comparison in a general tracial C*-algebra.
Testing against contractions suffices, so the exponential remainder needs
only two Hilbert norm bounds and no velocity bound in operator norm. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response
open SmoothTrace Threshold TracialUltrapower UnitaryConjugation NormedSpace
open scoped ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (cyc : ∀ a b, τ (a*b) = τ (b*a)) (h1 : τ 1 = 1)

omit [PartialOrder A] [StarOrderedRing A] in
theorem tracial_affine {X : A} (hx : IsSelfAdjoint X) (s t : ℝ) :
    cfc (fun x : ℝ => s + t*x) X = s • (1:A) + t • X := by
  rw [cfc_add X (fun _ : ℝ => s) (fun x : ℝ => t*x), cfc_const s X hx,
    Algebra.algebraMap_eq_smul_one, cfc_const_mul t (fun x : ℝ => x) X,
    cfc_id' ℝ X hx]

include cyc h1 in
theorem tracial_lipschitz_dual {X Y : A} (hx : IsSelfAdjoint X) (hy : IsSelfAdjoint Y)
    (f : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hlip : ∀ x y, |f x - f y| ≤ L * |x-y|)
    {D : ℝ} (hD : ∀ R : A, ‖R‖ ≤ 1 → ‖τ ((X-Y)*R)‖ ≤ D) :
    |(τ (cfc f X)).re - (τ (cfc f Y)).re| ≤ L*D := by
  let : Nontrivial A := ⟨0,1,fun h => zero_ne_one ((map_zero τ).symm.trans ((congrArg τ h).trans h1))⟩
  let r := 1+‖X‖+‖Y‖
  have hr : 0 < r := by unfold r;positivity
  let a := fun x : ℝ => 1 + r⁻¹*x
  let b := fun v : ℝ => f (r*(v-1))
  have hb : Continuous b := by
    exact (continuous_of_global_lip hL hlip).comp (show Continuous (fun v => r*(v-1)) by fun_prop)
  have hl (x y : ℝ) : |b x - b y| ≤ L*r * |x-y| := by
    apply (hlip _ _).trans_eq
    rw [←mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_pos hr,mul_assoc]
  have hrange {Z : A} (hz : IsSelfAdjoint Z) (hn : ‖Z‖ ≤ r) :
      spectrum ℝ (cfc a Z) ⊆ Interval := by
    unfold a
    rw [cfc_map_spectrum _ _ hz]
    rintro _ ⟨z,e,rfl⟩
    have h : |r⁻¹*z| ≤ 1 := by
      rw [abs_mul,abs_of_pos (by positivity : 0 < r⁻¹),inv_mul_le_iff₀ hr,mul_one]
      exact (spectrum.norm_le_norm_of_mem e).trans hn
    constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]
  have he {Z : A} (hz : IsSelfAdjoint Z) : cfc b (cfc a Z) = cfc f Z := by
    have ea : b ∘ a = f := by
      ext x
      simp only [Function.comp_apply,b,a,add_sub_cancel_left,←mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]
    rw [←cfc_comp b a Z hz hb.continuousOn (by unfold a;fun_prop),ea]
  have hd (R : A) (hR : ‖R‖ ≤ 1) :
      ‖τ ((cfc a X - cfc a Y)*R)‖ ≤ r⁻¹*D := by
    unfold a
    rw [tracial_affine hx,tracial_affine hy,add_sub_add_left_eq_sub,←smul_sub,
      smul_mul_assoc,←Complex.coe_smul,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < r⁻¹)]
    exact mul_le_mul_of_nonneg_left (hD _ hR) (by positivity)
  have h := tracial_lipschitz_interval τ cyc h1 (by positivity : 0 ≤ L*r) hl
    IsSelfAdjoint.cfc IsSelfAdjoint.cfc
    (hrange hx (by unfold r;linarith [norm_nonneg Y]))
    (hrange hy (by unfold r;linarith [norm_nonneg X])) hd
  rwa [he hx,he hy,←mul_assoc,mul_assoc L r,mul_inv_cancel₀ hr.ne',mul_one] at h

include cyc h1 in
theorem tracial_lipschitz (X Y : A) (hx : IsSelfAdjoint X) (hy : IsSelfAdjoint Y)
    (f : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hlip : ∀ x y, |f x - f y| ≤ L * |x-y|) :
    |(τ (cfc f X)).re - (τ (cfc f Y)).re| ≤ L*‖τ.toPreGNS (X-Y)‖ := by
  apply tracial_lipschitz_dual τ cyc h1 hx hy f L hL hlip
  intro R hR
  exact (trace_pair_bound τ cyc _ _).trans (mul_le_of_le_one_right
    (norm_nonneg _) ((traceTwoNorm_le τ h1 _).trans hR))

include cyc h1 in
theorem tracial_first_order (H Z K : A)
    (hH : IsSelfAdjoint H) (hZ : IsSelfAdjoint Z) (hK : star K = -K)
    (f : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hlip : ∀ x y, |f x - f y| ≤ L * |x-y|) :
    |(τ (cfc f (H+Z))).re - (τ (cfc f (H+Z+(K*H-H*K)))).re| ≤
      L * (4 * ‖H‖ * ‖τ.toPreGNS K‖^2 + 2 * ‖τ.toPreGNS K‖ * ‖τ.toPreGNS Z‖) := by
  let U : unitary A := ⟨exp ((1:ℝ) • K),exp_unitary K hK 1⟩
  have he : orbit K (H+Z) 1 = (U : A)*(H+Z)*star (U : A) := by
    change _ = exp ((1:ℝ) • K)*(H+Z)*star (exp ((1:ℝ) • K))
    rw [orbit,star_exp,star_smul,star_trivial,hK]
  rw [←conjugate τ cyc U _ _ (hH.add hZ) (continuous_of_global_lip hL hlip).continuousOn]
  apply tracial_lipschitz_dual τ cyc h1 ((hH.add hZ).conjugate (U:A))
    ((hH.add hZ).add (commutator_selfAdjoint K H hK hH)) f L hL hlip
  rw [←he]
  exact fun R hR => exponential_pair_remainder τ cyc H Z K R hK hR

private theorem cfc_trace_bound {X : A} {F G : ℝ → ℝ} (hf : Continuous F) (hg : Continuous G)
    (h : ∀ x ∈ spectrum ℝ X, |F x| ≤ G x) :
    |realTr τ (cfc F X)| ≤ realTr τ (cfc G X) := by
  rw [abs_le]
  refine ⟨?_,tr_mono τ (cfc_mono (fun x hx => (abs_le.mp (h x hx)).2)
    hf.continuousOn hg.continuousOn)⟩
  rw [←map_neg,←cfc_neg]
  exact tr_mono τ (cfc_mono (fun x hx => (abs_le.mp (h x hx)).1)
    hg.neg.continuousOn hf.continuousOn)

include h1 in
theorem tracial_block_error (X : A) (hx : IsSelfAdjoint X) (s t ρ e : ℝ)
    (f : ℝ → ℝ) (hf : Continuous f)
    (h : ∀ x ∈ spectrum ℝ X,
      |(f (s+t*x) - f s)/t^2 + (|x+ρ| - |ρ|)/2| ≤ e*(1+x^2)) :
    |((τ (cfc f (s • (1:A) + t • X))).re - f s)/t^2 +
      ((τ (cfc (fun x : ℝ => |x|) (X + ρ • (1:A)))).re - |ρ|)/2| ≤
      e * (1 + ‖τ.toPreGNS X‖^2) := by
  let F (x : ℝ) := f (s+t*x) - f s
  let G (x : ℝ) := |x+ρ| - |ρ|
  have hF : Continuous F := by unfold F;fun_prop
  have hG : Continuous G := by unfold G;fun_prop
  have he (x : ℝ) (hx' : x ∈ spectrum ℝ X) :
      |(t^2)⁻¹*F x + (2:ℝ)⁻¹*G x| ≤ e*(1+x^2) := by
    rw [←div_eq_inv_mul,←div_eq_inv_mul]
    exact h _ hx'
  have hb := cfc_trace_bound τ (F := fun x => (t^2)⁻¹*F x + (2:ℝ)⁻¹*G x)
    (G := fun x => e*(1+x^2)) (by fun_prop) (by fun_prop) he
  have hf' : cfc F X = cfc f (s • (1:A)+t • X) - f s • (1:A) := by
    unfold F
    rw [cfc_sub (fun x => f (s+t*x)) (fun _ => f s) X (by fun_prop),
      cfc_const _ _ hx,Algebra.algebraMap_eq_smul_one,←tracial_affine hx,
      ←cfc_comp f _ X hx hf.continuousOn]
    rfl
  have hg' : cfc G X = cfc (fun x : ℝ => |x|) (X+ρ • (1:A)) - |ρ| • (1:A) := by
    have e' : cfc (fun x : ℝ => x+ρ) X = X+ρ • (1:A) := by
      rw [cfc_add_const ρ (fun x => x) X (by fun_prop) hx,cfc_id' ℝ X hx,Algebra.algebraMap_eq_smul_one]
    unfold G
    rw [cfc_sub (fun x => |x+ρ|) (fun _ => |ρ|) X,cfc_const _ _ hx,
      Algebra.algebraMap_eq_smul_one,←e',←cfc_comp _ _ X hx]
    rfl
  have hone : realTr τ 1 = 1 := by change (τ 1).re = 1;rw [h1,Complex.one_re]
  rw [cfc_add X (fun x => (t^2)⁻¹*F x) (fun x => (2:ℝ)⁻¹*G x)
      (by fun_prop) (by fun_prop),cfc_const_mul _ F X hF.continuousOn,
    cfc_const_mul _ G X hG.continuousOn,hf',hg',
    cfc_const_mul e (fun x : ℝ => 1+x^2) X,cfc_const_add 1 (fun x : ℝ => x^2) X,
    map_one,cfc_pow_id X 2 hx,sq X] at hb
  simp only [map_add,map_sub,map_smul,smul_eq_mul,hone,mul_one,←div_eq_inv_mul] at hb
  rw [gnssq,hx.star_eq]
  exact hb

include h1 in
theorem tracial_clippedWave_corner (X : A) (hX : IsSelfAdjoint X)
    {U μ β κ δ s ρ η : ℝ}
    (hm : μ ∈ Set.Icc (0:ℝ) 1) (hb : β ∈ Set.Ioc (0:ℝ) (1/32))
    (hk : 0 < κ) (hd : δ ∈ Set.Ioc (0:ℝ) 1) (hl : s ∈ Set.Icc (0:ℝ) 4)
    (hx : spectrum ℝ (s • (1:A) + (κ*δ) • X) ⊆ Set.Icc (0:ℝ) 4)
    (hphase : ∃ n : ℤ, |invCurve U μ β s / δ - n - κ / rad μ β s * ρ| ≤ κ*η) :
    |((τ (cfc (clippedWave U μ β κ δ) (s • (1:A) + (κ*δ) • X))).re -
        clippedWave U μ β κ δ s)/(κ*δ)^2 +
      ((τ (cfc (fun x : ℝ => |x|) (X + ρ • (1:A)))).re - |ρ|)/2| ≤
      waveError ρ κ δ η * (1 + ‖τ.toPreGNS X‖^2) := by
  apply tracial_block_error τ h1 X hX s (κ*δ) ρ _ _
    (clippedWave_continuous U hm hb hk hd)
  rw [←tracial_affine hX,cfc_map_spectrum _ _ hX] at hx
  intro x h
  exact clippedWave_corner hm hb hk hd hl (hx ⟨x,h,rfl⟩) hphase

end SynchronousBinary.Tsirelson.Response
