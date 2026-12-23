import SynchronousBinary.Matrix.Spectral.MatrixSpectralDefinitions
import Mathlib.Tactic

/-! The grouped spectral projections of a Hermitian scalar matrix are an
orthogonal resolution of the identity and reconstruct the original matrix. -/
noncomputable section
namespace SynchronousBinary.MatrixSpectral
open Matrix
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Matrix I I ℂ}

lemma eigenvalue_mem (hH : H.IsHermitian) (i : I) : hH.eigenvalues i∈values hH := by
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩

lemma diagonal_resolution (hH : H.IsHermitian) (a : ℝ → ℂ) :
    (∑ r : Level hH, a r.val • diagonalProjection hH r.val)=
      Matrix.diagonal (fun i => a (hH.eigenvalues i)) := by
  classical
  ext i j
  by_cases hij : i=j
  · subst j
    simp only [Matrix.sum_apply,Matrix.smul_apply,diagonalProjection,Matrix.diagonal_apply_eq,
      smul_eq_mul,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_eq_single (⟨hH.eigenvalues i,eigenvalue_mem hH i⟩ : Level hH)]
    · simp
    · intro r _ hr
      rw [if_neg]
      intro he
      exact hr (Subtype.ext he.symm)
    · simp
  · simp [Matrix.sum_apply,Matrix.smul_apply,diagonalProjection,Matrix.diagonal_apply_ne _ hij]

lemma diagonal_projection (hH : H.IsHermitian) (r : ℝ) :
    IsStarProjection (diagonalProjection hH r) := by
  constructor
  · change (diagonalProjection hH r)*(diagonalProjection hH r)=diagonalProjection hH r
    rw [diagonalProjection,Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    split_ifs <;> simp_all
  · change (diagonalProjection hH r)ᴴ=diagonalProjection hH r
    simp only [diagonalProjection,Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    split_ifs <;> simp_all

lemma projection_isStarProjection (hH : H.IsHermitian) (r : ℝ) :
    IsStarProjection (projection hH r) :=
  (diagonal_projection hH r).map (Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary)

lemma projection_orthogonal (hH : H.IsHermitian) (r s : ℝ) (hrs : r≠s) :
    projection hH r*projection hH s=0 := by
  have hd : diagonalProjection hH r*diagonalProjection hH s=0 := by
    rw [diagonalProjection,diagonalProjection,Matrix.diagonal_mul_diagonal]
    rw [←Matrix.diagonal_zero]
    congr 1
    funext i
    split_ifs with hr hs
    · exact False.elim (hrs (hr.symm.trans hs))
    all_goals simp
  change (Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary) _ *
    (Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary) _=0
  rw [←map_mul,hd,map_zero]

theorem projection_sum (hH : H.IsHermitian) :
    (∑ r : Level hH, projection hH r.val)=1 := by
  have hd : (∑ r : Level hH, diagonalProjection hH r.val)=1 := by
    simpa only [one_smul,Matrix.diagonal_one] using diagonal_resolution hH (fun _ => 1)
  simp only [projection,←map_sum,hd,map_one]

theorem spectral_resolution (hH : H.IsHermitian) :
    (∑ r : Level hH, (r.val:ℂ) • projection hH r.val)=H := by
  simp only [projection,←map_smul,←map_sum,diagonal_resolution]
  exact hH.spectral_theorem.symm

lemma level_ne_zero (hH : H.IsHermitian) (hinv : IsUnit H) (r : Level hH) : r.val≠0 := by
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp r.property
  have hs := hH.eigenvalues_mem_spectrum_real i
  rw [hi] at hs
  intro hr
  rw [hr] at hs
  exact spectrum.zero_notMem ℝ hinv hs

theorem grouped_spectral_resolution (hH : H.IsHermitian) (hinv : IsUnit H) :
    (∀ r : Level hH, IsStarProjection (projection hH r.val)) ∧
      (∀ r s : Level hH, r≠s → projection hH r.val*projection hH s.val=0) ∧
      (∑ r : Level hH, projection hH r.val)=1 ∧
      (∑ r : Level hH, (r.val:ℂ) • projection hH r.val)=H ∧
      (∀ r : Level hH, r.val≠0) := by
  exact ⟨fun r => projection_isStarProjection hH r.val,
    fun r s hrs => projection_orthogonal hH r.val s.val (fun h => hrs (Subtype.ext h)),
    projection_sum hH,spectral_resolution hH,level_ne_zero hH hinv⟩

end SynchronousBinary.MatrixSpectral
