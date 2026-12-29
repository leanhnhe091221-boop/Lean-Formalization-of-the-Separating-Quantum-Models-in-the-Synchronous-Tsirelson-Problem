import SynchronousBinary.Tsirelson.PentagonalPolar
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Spectral interpolation selects the actual one-dimensional eigenspaces. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
namespace SynchronousBinary.Tsirelson.AppendixB

open Module
variable (u : Inputs)

theorem diagonalize (hp : (realK u).charpoly.roots = Finset.univ.val.map u.t) :
    ∃ f : Phys ≃ₐ[ℝ] Phys, f (realK u) = Matrix.diagonal u.t ∧
      ∀ A, (f A).trace = A.trace := by
  let L : Module.End ℝ (Fin 5 → ℝ) := (realK u).toLin'
  have he (i : Fin 5) : L.HasEigenvalue (u.t i) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly]
    unfold L
    rw [Matrix.charpoly_toLin',←Polynomial.mem_roots (realK u).charpoly_monic.ne_zero,hp]
    exact Multiset.mem_map.mpr ⟨i,Finset.mem_univ i,rfl⟩
  choose v hv using fun i => (he i).exists_hasEigenvector
  have hv' := L.eigenvectors_linearIndependent' u.t u.roots_strictMono.injective v hv
  have hdim : Fintype.card (Fin 5) = finrank ℝ (Fin 5 → ℝ) := by simp
  let b := basisOfLinearIndependentOfCardEqFinrank hv' hdim
  have hb (i : Fin 5) : L (b i) = u.t i • b i := by
    simp only [b,coe_basisOfLinearIndependentOfCardEqFinrank]
    exact (hv i).apply_eq_smul
  refine ⟨Matrix.toLinAlgEquiv'.trans (LinearMap.toMatrixAlgEquiv b),?_,?_⟩
  · change LinearMap.toMatrix b b L = _
    ext i j
    rw [LinearMap.toMatrix_apply,hb,map_smul,b.repr_self,Matrix.diagonal_apply]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]
  · intro A
    exact ((LinearMap.trace_eq_matrix_trace ℝ b A.toLin').symm).trans A.trace_toLin'_eq

def factorVal (i j k : Fin 5) : ℝ :=
  if i = j then 1 else (u.t i - u.t j)⁻¹ * (u.t k - u.t j)

theorem map_cutFactor (f : Phys ≃ₐ[ℝ] Phys) (hf : f (realK u) = Matrix.diagonal u.t)
    (i j : Fin 5) : f (cutFactor u i j) = Matrix.diagonal (factorVal u i j) := by
  by_cases h : i = j
  · rw [cutFactor,if_pos h,map_one]
    ext k l
    simp [Matrix.one_apply,Matrix.diagonal_apply,factorVal,h]
  rw [cutFactor,if_neg h,map_smul,map_sub,map_smul,map_one,hf]
  ext k l
  by_cases he : k = l
  · subst l; simp [factorVal,h]
  simp [he]

theorem map_spectral (f : Phys ≃ₐ[ℝ] Phys) (hf : f (realK u) = Matrix.diagonal u.t)
    (i : Fin 5) :
    f (spectral u i) = Matrix.diagonal fun k => if i = k then (1:ℝ) else 0 := by
  simp only [spectral,map_mul,map_cutFactor u f hf,Matrix.diagonal_mul_diagonal]
  congr 1
  funext k
  by_cases hik : i = k
  · subst k
    have h (j : Fin 5) : factorVal u i j i = 1 := by
      unfold factorVal
      split
      · rfl
      · next h => exact inv_mul_cancel₀ (sub_ne_zero.mpr (u.roots_strictMono.injective.ne h))
    simp [h]
  have hz : factorVal u i k k = 0 := by simp [factorVal,hik]
  rw [if_neg hik]
  simp only [mul_eq_zero]
  fin_cases k
  · exact Or.inl (Or.inl hz)
  · exact Or.inl (Or.inr hz)
  · exact Or.inr (Or.inl (Or.inl hz))
  · exact Or.inr (Or.inl (Or.inr hz))
  · exact Or.inr (Or.inr hz)

/-- Matrix identities in the coordinates of the fixed similarity of B.3. -/
def SpectralResolution (A : Phys) (t : Fin 5 → ℝ) (e : Fin 5 → Phys) : Prop :=
  StrictMono t ∧ (∑ i, e i) = 1 ∧ (∀ i, (e i).trace = 1) ∧
    (∀ i j, e i * e j = if i = j then e i else 0) ∧
    (∀ i, A * e i = t i • e i) ∧
    ∃ f : Phys ≃ₐ[ℝ] Phys, f A = Matrix.diagonal t ∧
      ∀ i, f (e i) = Matrix.diagonal fun j => if i = j then (1:ℝ) else 0

theorem spectral_resolution (hp : (realK u).charpoly.roots = Finset.univ.val.map u.t) :
    SpectralResolution (realK u) u.t (spectral u) := by
  obtain ⟨f,hf,ht⟩ := diagonalize u hp
  have he := map_spectral u f hf
  refine ⟨u.roots_strictMono, ?_,?_,?_,?_,f,hf,he⟩
  · apply f.injective
    rw [map_sum,map_one]
    ext i j
    simp [Matrix.sum_apply,he,Matrix.diagonal_apply,Matrix.one_apply]
  · intro i
    rw [← ht,he,Matrix.trace_diagonal]
    simp
  · intro i j
    apply f.injective
    rw [map_mul,apply_ite f,he,he,Matrix.diagonal_mul_diagonal,map_zero]
    by_cases hij : i = j
    · subst j
      simp
    rw [if_neg hij]
    ext k l
    by_cases hi : i = k
    · subst k
      simp [Matrix.diagonal_apply,Ne.symm hij]
    simp [Matrix.diagonal_apply,hi]
  · intro i
    apply f.injective
    rw [map_mul,hf,map_smul,he,Matrix.diagonal_mul_diagonal,← Matrix.diagonal_smul]
    congr 1
    funext k
    by_cases h : i = k <;> simp [h]

theorem centered_trace (hp : (realK u).charpoly.roots = Finset.univ.val.map u.t)
    (i : Fin 5) : (centerE u i).trace = 0 := by
  rw [centerE,Matrix.trace_sub,Matrix.trace_smul,(spectral_resolution u hp).2.2.1]
  norm_num

end SynchronousBinary.Tsirelson.AppendixB
