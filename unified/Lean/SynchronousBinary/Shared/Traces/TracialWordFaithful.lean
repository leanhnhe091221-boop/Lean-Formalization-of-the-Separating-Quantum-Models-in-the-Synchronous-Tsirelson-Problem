import SynchronousBinary.Shared.Traces.TracialWordAlgebra

/-! Cyclicity makes the vacuum trace faithful on the generated algebra. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.TracialWords
open FourWordSpan
open scoped InnerProductSpace
variable {ι : Type*} (f : List ι → ℂ) (hf : IsTracialWordState f)

theorem vacuumFunctional_star_mul (T : Hilbert f hf →L[ℂ] Hilbert f hf) :
    vacuumFunctional f hf (star T*T) =
      ⟪T (vacuum f hf), T (vacuum f hf)⟫_ℂ := by
  change ⟪vacuum f hf, T.adjoint (T (vacuum f hf))⟫_ℂ = _
  exact T.adjoint_inner_right _ _

theorem vacuumFunctional_star_mul_eq_zero_iff (T : Hilbert f hf →L[ℂ] Hilbert f hf) :
    vacuumFunctional f hf (star T*T) = 0 ↔ T (vacuum f hf) = 0 := by
  rw [vacuumFunctional_star_mul, inner_self_eq_zero]

theorem operator_eq_zero_of_wordVectors (T : Hilbert f hf →L[ℂ] Hilbert f hf)
    (hT : ∀ w, T (wordVector f hf w) = 0) : T = 0 := by
  have hp (p : WordPolynomial ι) :
      T ((toPreHilbert f hf p : PreHilbert f hf) : Hilbert f hf) = 0 := by
    induction p using Finsupp.induction_linear with
    | zero => simp [UniformSpace.Completion.coe_zero]
    | add p q hp hq => simp [map_add, UniformSpace.Completion.coe_add, hp, hq]
    | single w c =>
      have hc : Finsupp.single w c = c • Finsupp.single w (1 : ℂ) := by simp
      rw [hc, map_smul, UniformSpace.Completion.coe_smul, map_smul]
      change c • T (wordVector f hf w) = 0
      rw [hT, smul_zero]
  ext x
  change T x = 0
  induction x using UniformSpace.Completion.induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih p => exact hp p

theorem vacuumFunctional_generated_faithful
    (a : Hilbert f hf →L[ℂ] Hilbert f hf) (ha : a ∈ generatedAlgebra f hf)
    (hzero : vacuumFunctional f hf (star a*a) = 0) : a = 0 := by
  have hstar : star a (vacuum f hf) = 0 := by
    apply (vacuumFunctional_star_mul_eq_zero_iff f hf (star a)).mp
    rw [star_star, vacuumFunctional_generated_cyclic f hf ha
      (star_mem ha)]
    exact hzero
  apply operator_eq_zero_of_wordVectors f hf a
  intro w
  let x := wordValue (projectionOperator f hf) w
  have hx : x ∈ generatedAlgebra f hf :=
    StarSubalgebra.le_topologicalClosure _ (word_mem_allWordSpan _ w)
  have hax : a*x ∈ generatedAlgebra f hf := (generatedAlgebra f hf).mul_mem ha hx
  have hs : star (a*x) (vacuum f hf) = 0 := by
    rw [star_mul]
    change star x (star a (vacuum f hf)) = 0
    rw [hstar, map_zero]
  have haxzero : (a*x) (vacuum f hf) = 0 := by
    apply (vacuumFunctional_star_mul_eq_zero_iff f hf (a*x)).mp
    rw [vacuumFunctional_generated_cyclic f hf (star_mem hax) hax]
    have h := (vacuumFunctional_star_mul_eq_zero_iff f hf (star (a*x))).mpr hs
    simpa only [star_star] using h
  change a (x (vacuum f hf)) = 0 at haxzero
  rw [wordValue_vacuum] at haxzero
  exact haxzero

end SynchronousBinary.TracialWords
