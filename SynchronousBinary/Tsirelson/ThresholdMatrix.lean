import SynchronousBinary.Tsirelson.ThresholdFiller
import Mathlib.Analysis.Matrix.Order

/-! Lemma 11.1 in a full matrix algebra. Spectral diagonalization and its
twofold amplification convert the diagonal construction to an exact
operator identity, retaining the half-rank constraints. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Threshold
open Matrix
open scoped Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def doubledUnitary (U : unitary (Matrix ι ι ℂ)) :
    unitary (Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) := by
  refine ⟨fromBlocks U.val 0 0 U.val, mem_unitaryGroup_iff'.mpr ?_⟩
  have h : U.valᴴ * U.val = 1 := Unitary.coe_star_mul_self U
  simp only [star_eq_conjTranspose,fromBlocks_conjTranspose,conjTranspose_zero,
    fromBlocks_multiply,h,mul_zero,zero_mul,add_zero,zero_add,fromBlocks_one]

private theorem doubled_conjugation (U : unitary (Matrix ι ι ℂ)) (A : Matrix ι ι ℂ) :
    Unitary.conjStarAlgAut ℂ _ (doubledUnitary U) (fromBlocks A 0 0 A) =
    fromBlocks (Unitary.conjStarAlgAut ℂ _ U A) 0 0 (Unitary.conjStarAlgAut ℂ _ U A) := by
  simp only [Unitary.conjStarAlgAut_apply,doubledUnitary,star_eq_conjTranspose,
    fromBlocks_conjTranspose,conjTranspose_zero,fromBlocks_multiply,mul_zero,
    zero_mul,add_zero,zero_add]

theorem conjugate_doubled_filler {κ : Type*} [Fintype κ]
    (A : Matrix ι ι ℂ) (U : unitary (Matrix ι ι ℂ))
    (Q : κ → Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)
    (hQ : ∀ j, IsStarProjection (Q j)) (ht : ∀ j, (Q j).trace = (Fintype.card ι : ℂ))
    (hs : ∑ j, (Q j - (1/2:ℂ) • 1) = fromBlocks A 0 0 A) :
    ∃ P : κ → Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ,
      (∀ j, IsStarProjection (P j)) ∧ (∀ j, (P j).trace = (Fintype.card ι : ℂ)) ∧
      (∑ j, (P j - (1/2:ℂ) • 1)) =
        fromBlocks (Unitary.conjStarAlgAut ℂ _ U A) 0 0 (Unitary.conjStarAlgAut ℂ _ U A) := by
  let T := Unitary.conjStarAlgAut ℂ _ (doubledUnitary U)
  refine ⟨fun j => T (Q j),fun j => (hQ j).map T,?_,?_⟩
  · intro j
    dsimp only [T]
    rw [Unitary.conjStarAlgAut_apply,trace_mul_cycle,Unitary.coe_star_mul_self,one_mul,ht]
  · rw [← doubled_conjugation]
    simpa only [map_sum,map_sub,map_smul,map_one] using congrArg T hs

theorem eigenvalue_bounds [Nonempty ι] {L : ℕ} {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (hb : ‖H‖ ≤ L) (hz : H.trace = 0) :
    (∀ i, |hH.eigenvalues i| ≤ L) ∧ ∑ i, hH.eigenvalues i = 0 := by
  constructor
  · intro i
    rw [← Real.norm_eq_abs]
    exact (spectrum.norm_le_norm_of_mem (hH.eigenvalues_mem_spectrum_real i)).trans hb
  · rw [hH.trace_eq_sum_eigenvalues] at hz
    change ∑ i, (hH.eigenvalues i : ℂ) = 0 at hz
    rw [← Complex.ofReal_sum,Complex.ofReal_eq_zero] at hz
    exact hz

theorem matrix_filler [Nonempty ι] (L : ℕ) (hL : 0 < L) (H : Matrix ι ι ℂ)
    (hH : H.IsHermitian) (hb : ‖H‖ ≤ L) (hz : H.trace = 0) :
    ∃ P : Fin L × Fin 4 → Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ,
      (∀ j, IsStarProjection (P j)) ∧ (∀ j, (P j).trace = (Fintype.card ι : ℂ)) ∧
      (∑ j, (P j - (1/2:ℂ) • 1)) = fromBlocks H 0 0 H := by
  obtain ⟨he,hs⟩ := eigenvalue_bounds hH hb hz
  obtain ⟨Q,hQ,ht,hq⟩ := diagonal_filler L hL hH.eigenvalues he hs
  have hspec : Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
      (diagonal fun i => (hH.eigenvalues i : ℂ)) = H := hH.spectral_theorem.symm
  have h := conjugate_doubled_filler _ hH.eigenvectorUnitary Q hQ ht hq
  rwa [hspec] at h

end SynchronousBinary.Tsirelson.Threshold
