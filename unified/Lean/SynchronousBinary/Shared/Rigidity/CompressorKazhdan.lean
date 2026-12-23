/- Adapted from https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization/blob/216c052eafb48cc89ef2c7d7061800b18962d72c/ThomGame/Analysis/CompressorKazhdan.lean
   Ported to the project's pinned Lean/mathlib; original proof structure retained. -/
import SynchronousBinary.Shared.Rigidity.IntegralShearKazhdan
import SynchronousBinary.Shared.Rigidity.CompressorShearKazhdanGap

/-! Unconditional property (T) and a specified-generator gap for the actual compressor Q. -/

noncomputable section
namespace SynchronousBinary.Compressor

universe u

open MatrixAnalysis

theorem hasFiniteHilbertKazhdanSet : HasFiniteHilbertKazhdanSet.{u} GroupQ :=
  hasFiniteHilbertKazhdanSet_of_shear integralShear_hasFiniteHilbertKazhdanSet

def generatorKazhdanConstant : ℝ :=
  shearGeneratorKazhdanConstant integralShearKazhdanSet integralShearKazhdanConstant

theorem generatorKazhdanConstant_pos : 0 < generatorKazhdanConstant :=
  shearGeneratorKazhdanConstant_pos _ integralShearKazhdanConstant_pos

theorem generatorTuple_displacement
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : GroupQ →* (H ≃ₗᵢ[ℂ] H)) (x : H) (hx : x ∈ (hilbertUnitaryInvariants ρ)ᗮ) :
    ∃ j : Fin 48, generatorKazhdanConstant * ‖x‖ ≤ ‖ρ (generatorTuple j) x - x‖ :=
  generatorTuple_displacement_of_shear integralShearKazhdanSet integralShearKazhdanConstant
    integralShearKazhdanConstant_pos integralShear_hilbertKazhdanBound ρ x hx

theorem generatorTuple_energy
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : GroupQ →* (H ≃ₗᵢ[ℂ] H)) (x : H) (hx : x ∈ (hilbertUnitaryInvariants ρ)ᗮ) :
    generatorKazhdanConstant ^ 2 * ‖x‖ ^ 2 ≤ ∑ j : Fin 48, ‖ρ (generatorTuple j) x - x‖ ^ 2 :=
  generatorTuple_energy_of_shear integralShearKazhdanSet integralShearKazhdanConstant
    integralShearKazhdanConstant_pos integralShear_hilbertKazhdanBound ρ x hx

end SynchronousBinary.Compressor
