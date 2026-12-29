import SynchronousBinary.Tsirelson.RigidLiftProjections
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! Polar normalization of lifted columns between the lifted diagonal corners. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid.Reduction
open Filter
open scoped Topology CStarAlgebra

def inverseRoot (x : ℝ) := (Real.sqrt (max x (1/2)))⁻¹

lemma inverseRoot_cont : Continuous inverseRoot :=
  (Continuous.sqrt (by fun_prop)).inv₀ fun t =>
    (Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_right t _))).ne'

variable {B : Type*} [CStarAlgebra B]

lemma inverseRoot_id {D : B} (hd : IsSelfAdjoint D) (h : ‖D-1‖ < 1/2) :
    cfc inverseRoot D * D * cfc inverseRoot D = 1 := by
  let f := fun t : ℝ => t-1
  have cf : Continuous f := by unfold f; fun_prop
  have hf : cfc f D = D-1 := by
    rw [show f = (fun t : ℝ => t-1) by rfl,
      cfc_sub (fun t : ℝ => t) (fun _ : ℝ => 1) D continuous_id.continuousOn
        continuous_const.continuousOn,cfc_id' ℝ D hd,cfc_const_one ℝ D hd]
  have hspec (x : ℝ) (hx : x ∈ spectrum ℝ D) : 1/2 < x := by
    have ht := norm_apply_le_norm_cfc f D hx cf.continuousOn hd
    rw [hf,Real.norm_eq_abs] at ht
    change |x-1| ≤ _ at ht
    linarith [(abs_le.mp ht).1]
  have hmul : cfc (fun t => inverseRoot t * t) D = cfc inverseRoot D * D := by
    rw [cfc_mul inverseRoot (fun t : ℝ => t) D inverseRoot_cont.continuousOn
      continuous_id.continuousOn,cfc_id' ℝ D hd]
  rw [← hmul,← cfc_mul (fun t : ℝ => inverseRoot t * t) inverseRoot D (inverseRoot_cont.mul continuous_id).continuousOn
    inverseRoot_cont.continuousOn]
  refine Eq.trans (b := cfc (fun _ : ℝ => 1) D) ?_ (cfc_const_one ℝ D hd)
  apply cfc_congr
  intro x hx
  have he := hspec x hx
  have hp : 0 < x := by linarith
  dsimp only [inverseRoot]
  rw [max_eq_left he.le,mul_comm _ x,mul_assoc,← pow_two,inv_pow,Real.sq_sqrt hp.le,
    mul_inv_cancel₀ hp.ne']

lemma normalize {V P F : B} (hp : IsStarProjection P) (hf : IsStarProjection F)
    (hi : V*P = V) (ht : F*V=V)
    (h : ‖(star V * V + (1-P))-1‖ < 1/2) :
    let W := V * cfc inverseRoot (star V * V + (1-P))
    star W * W = P ∧ W*P=W ∧ F*W=W ∧ IsIdempotentElem (F - W*star W) := by
  let D := star V * V + (1-P)
  let K := cfc inverseRoot D
  let W := V * K
  have hD : IsSelfAdjoint D := (IsSelfAdjoint.star_mul_self V).add hp.one_sub.isSelfAdjoint
  have hK : IsSelfAdjoint K := IsSelfAdjoint.cfc
  have hd : D*P = star V*V := by
    rw [show D = star V * V + (1-P) from rfl,add_mul,hp.one_sub_mul_self,add_zero,
      mul_assoc,hi]
  have hpd : P*D = star V*V := by
    simpa only [star_mul,hD.star_eq,hp.isSelfAdjoint.star_eq,star_star] using congrArg star hd
  have hcom : Commute D P := hd.trans hpd.symm
  have hkp : K*P = P*K := (hcom.cfc_real inverseRoot).eq
  have he : star W * W = P := by
    change star (V*K)*(V*K) = P
    rw [star_mul,hK.star_eq,← mul_assoc,mul_assoc K,← hd,← mul_assoc,
      mul_assoc (K*D),← hkp,← mul_assoc]
    have hr : K*D*K = 1 := inverseRoot_id hD h
    rw [hr,one_mul]
  have hwp : W*P = W := initial_support hp he
  have hfw : F*W = W := by change F*(V*K) = V*K; rw [← mul_assoc,ht]
  have hwf : star W * F = star W := by
    simpa only [star_mul,hf.isSelfAdjoint.star_eq] using congrArg star hfw
  refine ⟨he,hwp,hfw,?_⟩
  change (F-W*star W)*(F-W*star W) = F-W*star W
  rw [sub_mul,mul_sub,mul_sub,hf.isIdempotentElem.eq,← mul_assoc F,hfw,
    mul_assoc W (star W) F,hwf,← mul_assoc,mul_assoc W (star W),he,hwp,sub_self,sub_zero]

variable (A : ℕ → Type*) [∀ i, CStarAlgebra (A i)] [∀ i, Nontrivial (A i)]

lemma lift_partial (P F : ProdAlg A)
    (hp : ∀ᶠ k in atTop, IsStarProjection (ev A k P))
    (hf : ∀ᶠ k in atTop, IsStarProjection (ev A k F))
    (u : Q A) (hi : star u * u = π A P) (ht : u * star u = π A F)
    (hup : u * π A P = u) (hfu : π A F * u = u) :
    ∃ W : ProdAlg A, π A W = u ∧ ∀ᶠ k in atTop,
      star (ev A k W) * ev A k W = ev A k P ∧
      ev A k W * ev A k P = ev A k W ∧
      ev A k F * ev A k W = ev A k W ∧
      ev A k W * star (ev A k W) = ev A k F := by
  obtain ⟨X,hx⟩ := surj A u
  change π A X = u at hx
  let V := F * X * P
  let D := star V * V + (star (1-P)*(1-P))
  let W := V * cfc inverseRoot D
  have hv : π A V = u := by
    dsimp only [V]
    rw [map_mul,map_mul,hx,hfu,hup]
  have hd : π A D = 1 := by
    dsimp only [D]
    have hp' : IsStarProjection (π A P) := by
      refine ⟨?_,by rw [← hi]; exact IsSelfAdjoint.star_mul_self u⟩
      change π A P * π A P = π A P
      rw [← hi,mul_assoc,hi,hup,hi]
    rw [map_add,map_mul _ (star V) V,map_mul _ (star (1-P)) (1-P),map_star,map_star,map_sub,map_one,hv,hi,
      hp'.one_sub.isSelfAdjoint.star_eq,hp'.one_sub.isIdempotentElem.eq,add_sub_cancel]
  have hs : IsSelfAdjoint D := (IsSelfAdjoint.star_mul_self V).add
    (IsSelfAdjoint.star_mul_self (1-P))
  have hw : π A W = u := by
    dsimp only [W]
    rw [map_mul,hv,(π A).map_cfc inverseRoot D inverseRoot_cont.continuousOn
      (map_continuous _) hs (hs.map _),hd,cfc_apply_one]
    norm_num [inverseRoot]
  have hn : ∀ᶠ k in atTop, ‖ev A k D-1‖ < 1/2 := by
    have he : ‖mk A (D-1)‖ < 1/2 := by
      change ‖π A (D-1)‖ < 1/2
      rw [map_sub,hd,map_one,sub_self,norm_zero]
      norm_num
    simpa only [map_sub,map_one] using
      (show ∀ᶠ k in atTop, ‖ev A k (D-1)‖ < 1/2 from eventual_bound A _ he)
  have he := ev_null A (a := F-W*star W) (by rw [map_sub,map_mul,map_star,hw,ht,sub_self])
  refine ⟨W,hw,?_⟩
  filter_upwards [hp,hf,hn,he] with k hpk hfk hnk hek
  have h₁ : ev A k V * ev A k P = ev A k V := by
    dsimp only [V]; rw [map_mul,mul_assoc,hpk.isIdempotentElem.eq]
  have h₂ : ev A k F * ev A k V = ev A k V := by
    dsimp only [V]; rw [map_mul,map_mul,← mul_assoc,← mul_assoc,hfk.isIdempotentElem.eq]
  have h₃ : ev A k D = star (ev A k V)*ev A k V + (1-ev A k P) := by
    dsimp only [D]; rw [map_add,map_mul _ (star V) V,map_mul _ (star (1-P)) (1-P),map_star,map_star,map_sub,map_one,
      hpk.one_sub.isSelfAdjoint.star_eq,hpk.one_sub.isIdempotentElem.eq]
  rw [h₃] at hnk
  have hh := normalize hpk hfk h₁ h₂ hnk
  have h₄ : ev A k W = ev A k V * cfc inverseRoot (star (ev A k V)*ev A k V + (1-ev A k P)) := by
    dsimp only [W]
    rw [map_mul,(ev A k).map_cfc inverseRoot D inverseRoot_cont.continuousOn
      (map_continuous _) hs (hs.map _),h₃]
  rw [map_sub,map_mul,map_star,h₄] at hek
  rw [h₄]
  exact ⟨hh.1,hh.2.1,hh.2.2.1,(sub_eq_zero.mp (contraction_fixed_zero hh.2.2.2.eq hek)).symm⟩

end SynchronousBinary.Tsirelson.Rigid.Reduction
