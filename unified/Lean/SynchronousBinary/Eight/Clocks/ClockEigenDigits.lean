import SynchronousBinary.Eight.Clocks.ClockCommonNegativePart
import Mathlib.Analysis.CStarAlgebra.Projection

/-! The clock digit is forced on each eigenspace; no spectral-cutoff projection
or commutation with the individual eigenspace is assumed. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ClockDynamics
open scoped ComplexOrder
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

lemma negative_eigen_zero (τ : A →ₚ[ℂ] ℂ) (hf : ∀ a, τ (star a*a)=0 → a=0)
    (X S : A) (hX : 0≤X) (lam : ℝ) (hlam : lam<0) (hXS : X*S=(lam:ℂ) • S) : S=0 := by
  have hp := τ.map_nonneg (star_left_conjugate_nonneg hX S)
  have hg := (Complex.nonneg_iff.mp (τ.map_nonneg (star_mul_self_nonneg S))).1
  have he : τ (star S*X*S)=(lam:ℂ)*τ (star S*S) := by
    rw [mul_assoc,hXS,mul_smul_comm,map_smul,smul_eq_mul]
  rw [he] at hp
  have hr : 0≤lam*(τ (star S*S)).re := by
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      using (Complex.nonneg_iff.mp hp).1
  apply ProjectionDifference.faithful_of_real_square_zero τ hf S
  nlinarith

theorem clock_eigen_digit (τ : A →ₚ[ℂ] ℂ) (hf : ∀ a, τ (star a*a)=0 → a=0)
    (E B A₀ X S : A) (hE : IsStarProjection E) (hB : IsStarProjection B)
    (hBE : B≤E) (hX : 0≤X) (hXE : X≤E) (hc : Commute B X)
    (r x y : ℝ) (hr : 1<r) (hy : 0<y) (hy1 : y≤1) (digit : Bool)
    (hscalar : y=2*x-r*(if digit then 1 else 0))
    (hrec : X=(2:ℝ) • A₀-r • B) (hES : E*S=S) (hAS : A₀*S=x • S) :
    B*S=(if digit then S else 0) ∧ X*S=y • S := by
  have hEB : E*B=B := (hB.le_iff_mul_eq_right hE).mp hBE
  have hXE' := (hE.mul_right_and_mul_left_of_nonneg_of_le hX hXE).1
  have hXP : X*S=(2*x) • S-r • (B*S) := by
    rw [hrec,sub_mul,smul_mul_assoc,smul_mul_assoc,hAS,smul_smul]
  have hXBP : X*(B*S)=(2*x-r) • (B*S) := by
    calc
      _=B*(X*S) := by rw [←mul_assoc,hc.symm.eq,mul_assoc]
      _=(2*x) • (B*S)-r • (B*S) := by
        rw [hXP,mul_sub,mul_smul_comm,mul_smul_comm,←mul_assoc,hB.isIdempotentElem.eq]
      _=_ := by module
  have hXW : X*((E-B)*S)=(2*x) • ((E-B)*S) := by
    calc
      _=X*S-X*(B*S) := by rw [←mul_assoc,mul_sub,hXE',sub_mul,mul_assoc]
      _=_ := by rw [hXP,hXBP,sub_mul,hES]; module
  have hEW : E*((E-B)*S)=(E-B)*S := by
    rw [←mul_assoc,mul_sub,hE.isIdempotentElem.eq,hEB]
  have hDW : (E-X)*((E-B)*S)=(1-2*x) • ((E-B)*S) := by
    rw [sub_mul,hEW,hXW]
    module
  cases digit with
  | false =>
    simp only [Bool.false_eq_true,if_false,mul_zero,sub_zero] at hscalar ⊢
    have hlam : 2*x-r<0 := by linarith
    have hz : B*S=0 := negative_eigen_zero τ hf X (B*S) hX (2*x-r) hlam
      (by simpa only [Complex.coe_smul] using hXBP)
    refine ⟨hz,?_⟩
    rw [hXP,hz,smul_zero,sub_zero,hscalar]
  | true =>
    simp only [if_true,mul_one] at hscalar ⊢
    have hlam : 1-2*x<0 := by linarith
    have hz : (E-B)*S=0 := negative_eigen_zero τ hf (E-X) ((E-B)*S)
      (sub_nonneg.mpr hXE) (1-2*x) hlam (by simpa only [Complex.coe_smul] using hDW)
    have hBS : B*S=S := by rw [sub_mul,hES,sub_eq_zero] at hz; exact hz.symm
    refine ⟨hBS,?_⟩
    rw [hXP,hBS,hscalar]
    module

end SynchronousBinary.ClockDynamics
