import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.LinearCombination

/-! Track a diagonal label under specialization. The diagonal cofactor
at that label stays nonzero. The corresponding column of the adjugate
is then an eigenvector with a nonzero component on the chosen block. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Permute
open Matrix
set_option maxHeartbeats 500000

variable {A B ι : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι A) (r : ι → A) (ψ : A →+* B)
    (hdiag : ψ.mapMatrix M = diagonal (fun i => ψ (r i)))
    (hsep : Function.Injective (fun i => ψ (r i)))
    (hroot : ∀ k, M.charpoly.eval (r k) = 0)

include hdiag hsep in
omit [IsDomain A] in
theorem cofactor_ne_zero (k : ι) :
    (scalar ι (r k) - M).adjugate k k ≠ 0 := by
  intro hz
  have hz' := congrArg ψ hz
  rw [map_zero] at hz'
  change ψ.mapMatrix (scalar ι (r k) - M).adjugate k k = 0 at hz'
  rw [RingHom.map_adjugate,map_sub,hdiag,scalar_apply,RingHom.mapMatrix_apply,
    diagonal_map (map_zero _),diagonal_sub,adjugate_diagonal,diagonal_apply_eq] at hz'
  refine (Finset.prod_ne_zero_iff.mpr ?_) hz'
  intro j hj
  exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (hsep h.symm))

omit [IsDomain A] in
private theorem row_two (Z : Matrix ι ι A) (hz : Z.det = 0) (k a b : ι) (hab : a ≠ b)
    (hs : ∀ j, j ≠ a → j ≠ b → Z k j = 0) :
    Z k a * Z.adjugate a a + Z k b * Z.adjugate b a = 0 := by
  have he : (Z * Z.adjugate) k a = 0 := by rw [mul_adjugate,hz,zero_smul,Matrix.zero_apply]
  rw [Matrix.mul_apply,← Finset.sum_subset (Finset.subset_univ ({a,b} : Finset ι))] at he
  · simpa [hab] using he
  · intro j _ hj
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
    rw [hs j hj.1 hj.2,zero_mul]

include hdiag hsep hroot in
theorem pair_root {a b : ι} (hab : a ≠ b)
    (hs : ∀ i j, i = a ∨ i = b → j ≠ a → j ≠ b → M i j = 0) :
    (r a - M a a) * (r a - M b b) = M a b * M b a := by
  let Z := scalar ι (r a) - M
  have hz : Z.det = 0 := by simpa only [eval_charpoly] using hroot a
  have h₁ := row_two Z hz a a b hab (by
    intro j hj hj'
    simp [Z,hs _ _ (.inl rfl) hj hj',Ne.symm hj])
  have h₂ := row_two Z hz b a b hab (by
    intro j hj hj'
    simp [Z,hs _ _ (.inr rfl) hj hj',Ne.symm hj'])
  have hh : Z a a * Z b b = Z a b * Z b a := by
    apply mul_right_cancel₀ (show Z.adjugate a a ≠ 0 from cofactor_ne_zero M r ψ hdiag hsep a)
    linear_combination Z b b * h₁ - Z a b * h₂
  simpa [Z,hab,hab.symm] using hh

include hdiag hsep hroot in
theorem single_root {k : ι} (hs : ∀ j, j ≠ k → M k j = 0) :
    r k = M k k := by
  let Z := scalar ι (r k) - M
  have hz : Z.det = 0 := by simpa only [eval_charpoly] using hroot k
  have he : (Z * Z.adjugate) k k = 0 := by rw [mul_adjugate,hz,zero_smul,Matrix.zero_apply]
  rw [Matrix.mul_apply,Finset.sum_eq_single k] at he
  · have h := (mul_eq_zero.mp he).resolve_right (cofactor_ne_zero M r ψ hdiag hsep k)
    simpa [Z,sub_eq_zero] using h
  · intro j _ hj
    simp [Z,hs j hj,Ne.symm hj]
  · simp

end SynchronousBinary.Tsirelson.Permute
