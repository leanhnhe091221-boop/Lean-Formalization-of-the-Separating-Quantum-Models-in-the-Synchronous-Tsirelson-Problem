import SynchronousBinary.Shared.Projections.ProjectionDifferenceTrace
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! The common negative part follows from an exact sum of nonnegative squares. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ProjectionDifference
open scoped ComplexOrder CStarAlgebra
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem trace_positive_product (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (a b : A) (ha : 0≤a) (hb : 0≤b) : 0≤τ (a*b) := by
  have hp := τ.map_nonneg (star_left_conjugate_nonneg ha (CFC.sqrt b))
  rw [(CFC.sqrt_nonneg b).isSelfAdjoint.star_eq,htr (CFC.sqrt b*a) (CFC.sqrt b),
    ←mul_assoc,CFC.sqrt_mul_sqrt_self b hb,htr] at hp
  exact hp

theorem faithful_of_real_square_zero (τ : A →ₚ[ℂ] ℂ)
    (hf : ∀ a, τ (star a*a)=0 → a=0) (a : A) (h : (τ (star a*a)).re=0) : a=0 := by
  apply hf a
  apply Complex.ext
  · exact h
  · exact (Complex.nonneg_iff.mp (τ.map_nonneg (star_mul_self_nonneg a))).2.symm

theorem common_negative_part_of_square_traces (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0)
    (H₀ H₁ B : A) (h₀ : IsSelfAdjoint H₀) (h₁ : IsSelfAdjoint H₁)
    (hB : 0≤B) (r : ℝ) (hr : 0≤r)
    (hn₀ : τ (H₀⁻*H₀⁻)=τ (((2:ℂ) • H₀-H₁-(r:ℂ) • B)*((2:ℂ) • H₀-H₁-(r:ℂ) • B)))
    (hn₁ : τ (H₁⁻*H₁⁻)=τ (((2:ℂ) • H₀-H₁-(r:ℂ) • B)*((2:ℂ) • H₀-H₁-(r:ℂ) • B))) :
    H₀⁻=H₁⁻ ∧ H₀⁻= -((2:ℂ) • H₀-H₁-(r:ℂ) • B) ∧
      H₁⁺=(2:ℂ) • H₀⁺-(r:ℂ) • B := by
  let N₀ := H₀⁻
  let N₁ := H₁⁻
  let U := (2:ℂ) • H₀-H₁-(r:ℂ) • B
  let W := H₁⁺+(r:ℂ) • B
  have hN₀ : IsSelfAdjoint N₀ := (CFC.negPart_nonneg H₀).isSelfAdjoint
  have hN₁ : IsSelfAdjoint N₁ := (CFC.negPart_nonneg H₁).isSelfAdjoint
  have hU : IsSelfAdjoint U := by
    change star ((2:ℂ) • H₀-H₁-(r:ℂ) • B)=(2:ℂ) • H₀-H₁-(r:ℂ) • B
    simp only [star_sub,star_smul,h₀.star_eq,h₁.star_eq,hB.isSelfAdjoint.star_eq,
      Complex.star_def,Complex.conj_ofReal,map_ofNat]
  have hW : 0≤W := by
    apply add_nonneg (CFC.posPart_nonneg H₁)
    simpa only [Complex.coe_smul] using smul_nonneg hr hB
  have hUN : U*N₀= -(2:ℂ) • (N₀*N₀)+N₁*N₀-W*N₀ := by
    have he₀ : H₀=H₀⁺-N₀ := (CFC.posPart_sub_negPart H₀ h₀).symm
    have he₁ : H₁=H₁⁺-N₁ := (CFC.posPart_sub_negPart H₁ h₁).symm
    conv_lhs =>
      dsimp only [U]
      rw [he₀,he₁]
    dsimp only [W]
    simp only [sub_mul,add_mul,smul_mul_assoc]
    rw [show H₀⁺*N₀=0 from CFC.posPart_mul_negPart H₀]
    module
  have hsum : τ (star (U+N₀)*(U+N₀))+τ (star (N₁-N₀)*(N₁-N₀))+
      2*τ (W*N₀)=0 := by
    simp only [star_add,star_sub,hU.star_eq,hN₀.star_eq,hN₁.star_eq,
      add_mul,mul_add,sub_mul,mul_sub,map_add,map_sub]
    rw [htr N₀ U,htr N₀ N₁,hUN,map_sub,map_add,map_smul]
    simp only [smul_eq_mul]
    change τ (N₀*N₀)=τ (U*U) at hn₀
    change τ (N₁*N₁)=τ (U*U) at hn₁
    rw [hn₀,hn₁]
    ring
  have ha := (Complex.nonneg_iff.mp (τ.map_nonneg (star_mul_self_nonneg (U+N₀)))).1
  have hb := (Complex.nonneg_iff.mp (τ.map_nonneg (star_mul_self_nonneg (N₁-N₀)))).1
  have hc := (Complex.nonneg_iff.mp (trace_positive_product τ htr W N₀ hW (CFC.negPart_nonneg H₀))).1
  have hs := congrArg Complex.re hsum
  simp only [Complex.add_re,Complex.mul_re,zero_mul,sub_zero,Complex.zero_re] at hs
  norm_num at hs
  rw [←star_add,←star_sub] at hs
  have hu : U+N₀=0 := faithful_of_real_square_zero τ hf _ (by linarith)
  have hn : N₁-N₀=0 := faithful_of_real_square_zero τ hf _ (by linarith)
  have heN : H₀⁻=H₁⁻ := (sub_eq_zero.mp hn).symm
  refine ⟨heN,?_,?_⟩
  · change N₀= -U
    exact eq_neg_of_add_eq_zero_left (add_comm U N₀ ▸ hu)
  · have he₀ : H₀⁺-N₀=H₀ := CFC.posPart_sub_negPart H₀ h₀
    have he₁ : H₁⁺-N₀=H₁ := by
      change H₁⁺-H₀⁻=H₁
      rw [heN]
      exact CFC.posPart_sub_negPart H₁ h₁
    have he : (2:ℂ) • H₀⁺-(r:ℂ) • B-H₁⁺=0 := by
      calc
        _=(2:ℂ) • (H₀⁺-N₀)-(H₁⁺-N₀)-(r:ℂ) • B+N₀ := by module
        _=U+N₀ := by rw [he₀,he₁]
        _=0 := hu
    exact (sub_eq_zero.mp he).symm

end SynchronousBinary.ProjectionDifference
