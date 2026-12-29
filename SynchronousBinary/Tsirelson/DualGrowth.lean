import SynchronousBinary.MatrixUltraproductDiffuse
import SynchronousBinary.MatrixAmplification

/-! §4.1. Tensoring with identities of increasing size embeds any matrix
limit in a diffuse one with the trace unchanged on all words. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace SynchronousBinary.Tsirelson.Dual
open MatrixAnalysis Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator CStarAlgebra

def copies (k d : ℕ) : CMatrix d →⋆ₐ[ℂ] CMatrix (k*d) :=
  let F : CMatrix d →⋆ₐ[ℂ] Matrix (Fin k) (Fin k) (CMatrix d) :=
    { Matrix.scalarAlgHom (Fin k) ℂ with
      map_star' := by
        intro x
        ext i j
        by_cases he : i = j
        · subst j; simp [Matrix.star_apply]
        · simp [Matrix.star_apply, he, Ne.symm he, Matrix.scalar_apply] }
  (matrixBlockFlatten k d).toStarAlgHom.comp (CStarMatrix.ofMatrixStarAlgEquiv.toStarAlgHom.comp F)

theorem copies_trace {k d : ℕ} (hk : 0 < k) (x : CMatrix d) :
    normalizedTrace (copies k d x) = normalizedTrace x := by
  change normalizedTrace (matrixBlockFlatten k d
    (CStarMatrix.ofMatrixStarAlgEquiv (Matrix.scalar (Fin k) x))) = _
  rw [matrixBlockFlatten_normalizedTrace]
  change (∑ i, normalizedTrace ((Matrix.scalar (Fin k) x) i i)) / (k : ℂ) = _
  simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have ne : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

variable (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) (U : Ultrafilter ℕ)
def large (i : ℕ) := (i+1)*d i

theorem large_pos (i : ℕ) (hd : ∀ n, 0 < d n) : 0 < large d i :=
  Nat.mul_pos (Nat.succ_pos _) (hd i)

theorem large_grows (hd : ∀ n, 0 < d n) (hU : (U : Filter ℕ) ≤ atTop) :
    Tendsto (large d) (U : Filter ℕ) atTop := by
  apply Tendsto.mono_left _ hU
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop b] with n hn
  unfold large
  nlinarith [hd n]

def copySequence : BoundedMatrixSequence d →⋆ₐ[ℂ] BoundedMatrixSequence (large d) where
  toFun X := ⟨fun n => copies (n+1) (d n) (X.val n), by
    obtain ⟨K, hK, hb⟩ := BoundedMatrixSequence.bound d X
    exact ⟨K, hK, fun n => (NonUnitalStarAlgHom.norm_apply_le (copies (n+1) (d n)) _).trans (hb n)⟩⟩
  map_one' := Subtype.ext (funext fun n => map_one (copies (n+1) (d n)))
  map_zero' := Subtype.ext (funext fun n => map_zero (copies (n+1) (d n)))
  map_add' _ _ := Subtype.ext (funext fun n => map_add (copies (n+1) (d n)) _ _)
  map_mul' _ _ := Subtype.ext (funext fun n => map_mul (copies (n+1) (d n)) _ _)
  map_star' _ := Subtype.ext (funext fun n => map_star (copies (n+1) (d n)) _)
  commutes' c := Subtype.ext (funext fun n => (copies (n+1) (d n)).commutes c)

def copyUp := (matrixQuotientStarAlgHom (large d) (U : Filter ℕ)).comp (copySequence d)

include hd in
theorem copyUp_trace (X : BoundedMatrixSequence d) :
    matrixUltratrace (large d) (fun i => large_pos d i hd) U (copyUp d U X) =
      matrixUltratrace d hd U (matrixQuotientStarAlgHom d (U : Filter ℕ) X) := by
  change matrixSequenceUltratrace (large d) U (copySequence d X) = matrixSequenceUltratrace d U X
  unfold matrixSequenceUltratrace
  apply congrArg (limUnder (U : Filter ℕ))
  exact funext fun i => copies_trace (Nat.succ_pos i) (X.val i)

include hd in
theorem copyUp_congr {X Y : BoundedMatrixSequence d}
    (h : matrixQuotientStarAlgHom d (U : Filter ℕ) X = matrixQuotientStarAlgHom d (U : Filter ℕ) Y) :
    copyUp d U X = copyUp d U Y := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (matrixUltratrace_faithful _ (fun i => large_pos d i hd) U _).mp
  rw [← map_star, ← map_mul, copyUp_trace d hd U, map_mul, map_star, map_sub, h,
    sub_self, mul_zero, matrixUltratrace_zero]

include hd in
theorem growing_map :
    ∃ F : MatrixTracialQuotient d (U : Filter ℕ) →⋆ₐ[ℂ]
      MatrixTracialQuotient (large d) (U : Filter ℕ),
      ∀ x, matrixUltratrace (large d) (fun i => large_pos d i hd) U (F x) =
        matrixUltratrace d hd U x := by
  let q := matrixQuotientStarAlgHom d (U : Filter ℕ)
  have surj : Function.Surjective q := matrixQuotientMk_surjective d (U : Filter ℕ)
  choose lift hl using surj
  let F : MatrixTracialQuotient d (U : Filter ℕ) →⋆ₐ[ℂ]
      MatrixTracialQuotient (large d) (U : Filter ℕ) :=
    { toFun := fun x => copyUp d U (lift x)
      map_one' := by rw [← map_one (copyUp d U)]; apply copyUp_congr d hd U; exact (hl _).trans (map_one q).symm
      map_zero' := by rw [← map_zero (copyUp d U)]; apply copyUp_congr d hd U; exact (hl _).trans (map_zero q).symm
      map_add' := by
        intro x y
        rw [← map_add]
        apply copyUp_congr d hd U
        exact (hl _).trans (by rw [map_add, show matrixQuotientStarAlgHom d (U : Filter ℕ) = q from rfl, hl, hl])
      map_mul' := by
        intro x y
        rw [← map_mul]
        apply copyUp_congr d hd U
        exact (hl _).trans (by rw [map_mul, show matrixQuotientStarAlgHom d (U : Filter ℕ) = q from rfl, hl, hl])
      map_star' := by
        intro x
        rw [← map_star]
        apply copyUp_congr d hd U
        exact (hl _).trans (by rw [map_star, show matrixQuotientStarAlgHom d (U : Filter ℕ) = q from rfl, hl])
      commutes' := by
        intro c
        rw [← (copyUp d U).commutes]
        apply copyUp_congr d hd U
        exact (hl _).trans (q.commutes c).symm }
  refine ⟨F, fun x => ?_⟩
  exact (copyUp_trace d hd U (lift x)).trans (congrArg _ (hl x))

end SynchronousBinary.Tsirelson.Dual
