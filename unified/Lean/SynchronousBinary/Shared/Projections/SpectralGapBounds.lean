import SynchronousBinary.Shared.Projections.SpectralExpansionDefinitions
import SynchronousBinary.Shared.Projections.FiniteSpectralSylvester

/-! A uniform explicit spectral gap and a radius controlling the normal-form perturbation. -/
noncomputable section
namespace SynchronousBinary.FiniteSpectral
open scoped BigOperators
variable {I : Type*} [Fintype I]

lemma spectralGap_pos (ν : I → ℝ) : 0<spectralGap ν := by
  apply inv_pos.mpr
  have h : 0≤∑ i, |ν i|⁻¹ := Finset.sum_nonneg (fun i _ => inv_nonneg.mpr (abs_nonneg _))
  linarith

lemma spectralGap_le (ν : I → ℝ) (hν : ∀ i, ν i≠0) (i : I) : spectralGap ν≤|ν i| := by
  have hs : 0≤∑ j, |ν j|⁻¹ := Finset.sum_nonneg (fun j _ => inv_nonneg.mpr (abs_nonneg _))
  have hi : |ν i|⁻¹≤1+∑ j, |ν j|⁻¹ := by
    have h := Finset.single_le_sum (s:=Finset.univ)
      (fun j _ => inv_nonneg.mpr (abs_nonneg (ν j))) (Finset.mem_univ i)
    linarith
  have hp : 0 < |ν i| := abs_pos.mpr (hν i)
  change (1+∑ j, |ν j|⁻¹)⁻¹≤|ν i|
  have hb := (inv_le_inv₀ (show 0<1+∑ j, |ν j|⁻¹ by linarith)
    (inv_pos.mpr hp)).mpr hi
  rw [inv_inv] at hb
  exact hb

lemma expansionRadius_pos (ν : I → ℝ) : 0<expansionRadius ν := by
  have hS := sylvesterBound_nonneg ν
  exact lt_min (by norm_num) (div_pos (spectralGap_pos ν) (by positivity))

lemma normal_perturbation_small {A : Type*} [CStarAlgebra A]
    (ν : I → ℝ) (D C : A) (hD : ‖D‖≤2) (hC : ‖C‖≤3*sylvesterBound ν)
    (t : ℝ) (ht : |t|<expansionRadius ν) :
    |t|≤1 ∧ ‖t • D+t^2 • C‖<spectralGap ν := by
  have hS := sylvesterBound_nonneg ν
  have ht1 : |t|<1 := lt_of_lt_of_le ht (min_le_left _ _)
  have hts : |t|<spectralGap ν/(2*(3+3*sylvesterBound ν)) :=
    lt_of_lt_of_le ht (min_le_right _ _)
  have hd : 0<2*(3+3*sylvesterBound ν) := by positivity
  have hm := (lt_div_iff₀ hd).mp hts
  have hp : |t|^2≤|t| := by nlinarith [abs_nonneg t]
  refine ⟨ht1.le,?_⟩
  calc
    _≤‖t • D‖+‖t^2 • C‖ := norm_add_le _ _
    _=|t| * ‖D‖+|t|^2*‖C‖ := by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_pow]
    _≤|t| * 2+|t|^2*(3*sylvesterBound ν) := by gcongr
    _≤|t| * (2*(3+3*sylvesterBound ν)) := by
      have h := mul_le_mul_of_nonneg_right hp (show 0≤3*sylvesterBound ν by positivity)
      nlinarith [abs_nonneg t,mul_nonneg (abs_nonneg t) hS]
    _<spectralGap ν := hm

end SynchronousBinary.FiniteSpectral
