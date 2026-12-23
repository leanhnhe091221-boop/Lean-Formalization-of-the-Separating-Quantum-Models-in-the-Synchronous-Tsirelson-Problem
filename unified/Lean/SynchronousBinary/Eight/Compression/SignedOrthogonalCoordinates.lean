import Mathlib.LinearAlgebra.QuadraticForm.Real
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Tactic

noncomputable section
namespace SynchronousBinary
open scoped BigOperators

theorem diagonal_isometry_pairing {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : LinearMap.BilinForm ℝ E) (hB : B.IsSymm) {n : ℕ} (w : Fin n → ℝ)
    (e : B.toQuadraticMap.IsometryEquiv (QuadraticMap.weightedSumSquares ℝ w))
    (x y : Fin n → ℝ) : B (e.symm x) (e.symm y)=∑ i, w i*x i*y i := by
  have hx := e.symm.map_app x
  have hy := e.symm.map_app y
  have hxy := e.symm.map_app (x+y)
  simp only [LinearMap.BilinMap.toQuadraticMap_apply,
    QuadraticMap.weightedSumSquares_apply, smul_eq_mul] at hx hy hxy
  rw [map_add, LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
    LinearMap.BilinForm.add_right, hB.eq (e.symm y) (e.symm x)] at hxy
  have he : (∑ i, w i*((x+y) i*(x+y) i))=
      (∑ i, w i*(x i*x i))+(∑ i, w i*(y i*y i))+2*(∑ i, w i*x i*y i) := by
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply]
    ring
  rw [he] at hxy
  linarith

theorem exists_signed_orthogonal_coordinates {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (B : LinearMap.BilinForm ℝ E) (hB : B.IsSymm)
    (m : ℕ) (Vpos Vneg : Submodule ℝ E)
    (hdpos : m≤Module.finrank ℝ Vpos) (hdneg : m≤Module.finrank ℝ Vneg)
    (hpos : ∀ x∈Vpos, x≠0 → 0<B x x) (hneg : ∀ x∈Vneg, x≠0 → B x x<0) :
    ∃ ep en : Fin m → E,
      (∀ i j, B (ep i) (ep j)=(if i=j then 1 else 0)) ∧
      (∀ i j, B (en i) (en j)=(if i=j then -1 else 0)) ∧
      (∀ i j, B (ep i) (en j)=0) := by
  classical
  let Q := B.toQuadraticMap
  obtain ⟨w, hw, ⟨e⟩⟩ := QuadraticForm.equivalent_one_zero_neg_one_weighted_sum_squared Q
  have hposQ : (Q.restrict Vpos).PosDef := by
    intro x hx
    exact hpos x x.property (by simpa using hx)
  have hnegQ : ((-Q).restrict Vneg).PosDef := by
    intro x hx
    change 0< -B x x
    linarith [hneg x x.property (by simpa using hx)]
  have hcp : m≤Fintype.card {i // 0<w i} := by
    have hc := hdpos.trans (le_sigPos_of_posDef Q hposQ)
    rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares (show QuadraticMap.Equivalent Q _ from ⟨e⟩)] at hc
    have heq : Fintype.card {i // 0<w i}={i | 0<w i}.ncard := by
      exact (Fintype.card_congr (show {i // 0<w i} ≃ ↑{i | 0<w i} from Equiv.refl _)).trans
        (Set.fintypeCard_eq_ncard _)
    rw [heq]
    exact hc
  have hcn : m≤Fintype.card {i // w i<0} := by
    have hc := hdneg.trans (le_sigNeg_of_negDef Q hnegQ)
    rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares (show QuadraticMap.Equivalent Q _ from ⟨e⟩)] at hc
    have heq : Fintype.card {i // w i<0}={i | w i<0}.ncard := by
      exact (Fintype.card_congr (show {i // w i<0} ≃ ↑{i | w i<0} from Equiv.refl _)).trans
        (Set.fintypeCard_eq_ncard _)
    rw [heq]
    exact hc
  obtain ⟨ip⟩ := Function.Embedding.nonempty_of_card_le (by simpa using hcp :
    Fintype.card (Fin m)≤Fintype.card {i // 0<w i})
  obtain ⟨ineg⟩ := Function.Embedding.nonempty_of_card_le (by simpa using hcn :
    Fintype.card (Fin m)≤Fintype.card {i // w i<0})
  have hwp (i : Fin m) : w (ip i).val=1 := by
    rcases hw (ip i).val with h | h | h
    · linarith [(ip i).property]
    · linarith [(ip i).property]
    · exact h
  have hwn (i : Fin m) : w (ineg i).val= -1 := by
    rcases hw (ineg i).val with h | h | h
    · exact h
    · linarith [(ineg i).property]
    · linarith [(ineg i).property]
  have hpij (i j : Fin m) : (ip i).val=(ip j).val ↔ i=j := by
    exact ⟨fun h => ip.injective (Subtype.ext h), fun h => congrArg (fun k => (ip k).val) h⟩
  have hnij (i j : Fin m) : (ineg i).val=(ineg j).val ↔ i=j := by
    exact ⟨fun h => ineg.injective (Subtype.ext h), fun h => congrArg (fun k => (ineg k).val) h⟩
  have hpn (i j : Fin m) : (ip i).val≠(ineg j).val := by
    intro h
    have := hwp i
    rw [h, hwn j] at this
    norm_num at this
  refine ⟨fun i => e.symm (Pi.single (ip i).val 1),
    fun i => e.symm (Pi.single (ineg i).val 1), ?_, ?_, ?_⟩
  · intro i j
    rw [diagonal_isometry_pairing B hB w e]
    simp [Pi.single_apply, hpij, hwp, eq_comm]
  · intro i j
    rw [diagonal_isometry_pairing B hB w e]
    simp [Pi.single_apply, hnij, hwn, eq_comm]
  · intro i j
    rw [diagonal_isometry_pairing B hB w e]
    simp [Pi.single_apply, Ne.symm (hpn i j)]

end SynchronousBinary
