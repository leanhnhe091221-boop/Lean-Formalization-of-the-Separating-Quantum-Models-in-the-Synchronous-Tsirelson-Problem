import SynchronousBinary.Tsirelson.WeightedHornMore

/-! Rational mixtures of two simultaneous finite matrix trials. The mixing
homomorphism is contractive on the product C*-algebra, so the same bound
on the operators suffices for every denominator. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn
open MatrixAnalysis
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

def directSum (n d : ℕ) : (Fin n → CMatrix d) →⋆ₐ[ℂ] CMatrix (n*d) :=
  let D : (Fin n → CMatrix d) →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) (CMatrix d) :=
    { Matrix.diagonalAlgHom ℂ with
      map_star' := by
        intro f
        change Matrix.diagonal (star f) = star (Matrix.diagonal f)
        simp [Matrix.star_eq_conjTranspose] }
  (matrixBlockFlatten n d).toStarAlgHom.comp (CStarMatrix.ofMatrixStarAlgEquiv.toStarAlgHom.comp D)

theorem directSum_trace (n d : ℕ) (X : Fin n → CMatrix d) :
    normalizedTrace (directSum n d X) = (∑ i, normalizedTrace (X i)) / (n : ℂ) := by
  change normalizedTrace (matrixBlockFlatten n d
    (CStarMatrix.ofMatrixStarAlgEquiv (Matrix.diagonal X))) = _
  rw [matrixBlockFlatten_normalizedTrace]
  change (∑ i, normalizedTrace (Matrix.diagonal X i i)) / (n : ℂ) = _
  simp only [Matrix.diagonal_apply_eq]

theorem matrix_mixture {d e n m : ℕ} (hd : 0 < d) (he : 0 < e)
    (hn : 0 < n) (hm : m ≤ n) :
    ∃ (k : ℕ) (_ : 0 < k) (F : CMatrix d × CMatrix e →⋆ₐ[ℂ] CMatrix k),
      ∀ x y, (normalizedTrace (F (x,y))).re =
        ((m:ℝ)/n) * (normalizedTrace x).re + (1 - (m:ℝ)/n) * (normalizedTrace y).re := by
  have same : ∃ G : CMatrix e →⋆ₐ[ℂ] CMatrix (e*d),
      ∀ y, normalizedTrace (G y) = normalizedTrace y := by
    rw [Nat.mul_comm e d]
    exact ⟨Dual.copies d e,Dual.copies_trace hd⟩
  obtain ⟨G,hG⟩ := same
  let P : CMatrix d × CMatrix e →⋆ₐ[ℂ] (Fin n → CMatrix (e*d)) :=
    { toFun := fun x i => if i.val < m then Dual.copies e d x.1 else G x.2
      map_one' := by ext1 i; simp
      map_zero' := by ext1 i; simp
      map_mul' := by intro a b; ext1 i; simp; split <;> rfl
      map_add' := by intro a b; ext1 i; simp; split <;> rfl
      map_star' := by intro a; ext1 i; simp; split <;> exact map_star _ _
      commutes' := by
        intro c
        ext1 i
        change (if i.val < m then Dual.copies e d (algebraMap ℂ _ c) else G (algebraMap ℂ _ c)) =
          algebraMap ℂ (CMatrix (e*d)) c
        split
        · exact (Dual.copies e d).commutes c
        · exact G.commutes c }
  refine ⟨n*(e*d),by positivity,(directSum n (e*d)).comp P,?_⟩
  intro x y
  have card : (Finset.univ.filter (fun i : Fin n => i.val < m)).card = m := by
    rcases hm.eq_or_lt with h|h
    · subst m
      simp
    · let j : Fin n := ⟨m,h⟩
      rw [show (Finset.univ.filter (fun i : Fin n => i.val < m)) = Finset.Iio j by
        ext i; simp [Fin.lt_def,j], Fin.card_Iio]
  have eq (i : Fin n) : normalizedTrace (P (x,y) i) =
      (if i.val < m then normalizedTrace x - normalizedTrace y else 0) + normalizedTrace y := by
    change normalizedTrace (if i.val < m then Dual.copies e d x else G y) = _
    split <;> simp [Dual.copies_trace he,hG]
  rw [StarAlgHom.comp_apply, directSum_trace]
  simp only [eq, Finset.sum_add_distrib,← Finset.sum_filter, Finset.sum_const, card,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Complex.div_natCast_re,
    Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, Complex.sub_re]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

end SynchronousBinary.Tsirelson.Weighted.Horn
