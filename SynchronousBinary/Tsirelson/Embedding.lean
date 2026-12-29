import SynchronousBinary.MatrixQuotientMomentApproximation
import SynchronousBinary.MatrixAmplification

/-!
# Matrix amplifications of tracial quotients (§§4 and 17)

A bounded sequence is chosen for each of the finitely many entries of a
matrix over a tracial quotient. Flattening the blocks gives a bounded
sequence of larger matrices. Equality modulo the null ideal follows from
the normalized trace identity and faithfulness. In particular, lifting
projections in the *larger* quotient gives genuine matrix projections.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

namespace SynchronousBinary.Tsirelson
open Filter MatrixAnalysis
open scoped Topology MatrixOrder ComplexOrder Matrix.Norms.L2Operator CStarAlgebra

namespace Amplify
variable {κ : Type*} {k : ℕ}

abbrev Block (k : ℕ) (A : Type*) := Matrix (Fin k) (Fin k) A

def onEntries {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] (f : A →⋆ₐ[ℂ] B) :
    Block k A →⋆ₐ[ℂ] Block k B :=
  { f.toAlgHom.mapMatrix with
    map_star' := by
      intro X
      apply Matrix.ext
      intro i j
      exact map_star f (X j i) }

theorem onEntries_apply {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] (f : A →⋆ₐ[ℂ] B) (X : Block k A) (i j : Fin k) :
    onEntries f X i j = f (X i j) := rfl

open CStarMatrix WithCStarModule in
private theorem norm_blocks {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (M : CStarMatrix (Fin k) (Fin k) A) : ‖M‖ ≤ ∑ j, ∑ i, ‖M i j‖ := by
  rw [CStarMatrix.norm_def]
  refine (toCLM M).opNorm_le_bound (by positivity) fun v => ?_
  simp only [toCLM_apply_eq_sum, Finset.sum_mul]
  apply pi_norm_le_sum_norm _ |>.trans
  gcongr with i _
  change ‖∑ j, v j * M j i‖ ≤ _
  apply norm_sum_le _ _ |>.trans
  gcongr with j _
  apply norm_mul_le _ _ |>.trans
  rw [mul_comm]
  gcongr
  exact norm_apply_le_norm v j

variable (d : κ → ℕ)

def eval (n : κ) : BoundedMatrixSequence d →⋆ₐ[ℂ] CMatrix (d n) where
  toFun X := X.val n
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

def atCoord (k : ℕ) (n : κ) :
    Block k (BoundedMatrixSequence d) →⋆ₐ[ℂ] CMatrix (k * d n) :=
  (matrixBlockFlatten k (d n)).toStarAlgHom.comp
    (CStarMatrix.ofMatrixStarAlgEquiv.toStarAlgHom.comp (onEntries (eval d n)))

private theorem block_bound (X : Block k (BoundedMatrixSequence d)) :
    OperatorBounded (fun n => k * d n) (fun n => atCoord d k n X) := by
  choose K hK hb using fun i j => BoundedMatrixSequence.bound d (X i j)
  refine ⟨∑ j, ∑ i, K i j, Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => hK i j, ?_⟩
  intro n
  let M : CStarMatrix (Fin k) (Fin k) (CMatrix (d n)) :=
    CStarMatrix.ofMatrixStarAlgEquiv (onEntries (eval d n) X)
  change ‖matrixBlockFlatten k (d n) M‖ ≤ _
  rw [StarAlgEquiv.norm_map]
  refine (norm_blocks M).trans (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_)
  exact hb i j n

def flatten (k : ℕ) :
    Block k (BoundedMatrixSequence d) →⋆ₐ[ℂ] BoundedMatrixSequence (fun n => k * d n) where
  toFun X := ⟨fun n => atCoord d k n X, block_bound d X⟩
  map_zero' := Subtype.ext (funext fun n => map_zero (atCoord d k n))
  map_one' := Subtype.ext (funext fun n => map_one (atCoord d k n))
  map_add' X Y := Subtype.ext (funext fun n => map_add (atCoord d k n) X Y)
  map_mul' X Y := Subtype.ext (funext fun n => map_mul (atCoord d k n) X Y)
  commutes' c := Subtype.ext (funext fun n => (atCoord d k n).commutes c)
  map_star' X := Subtype.ext (funext fun n => map_star (atCoord d k n) X)

variable (hd : ∀ n, 0 < d n) (U : Ultrafilter κ)

def down (k : ℕ) := onEntries (k := k) (matrixQuotientStarAlgHom d (U : Filter κ))
def up (k : ℕ) :=
  (matrixQuotientStarAlgHom (fun n => k * d n) (U : Filter κ)).comp (flatten d k)

theorem down_surjective : Function.Surjective (down d U k) := by
  intro X
  choose Y hY using fun i j => matrixQuotientMk_surjective d (U : Filter κ) (X i j)
  exact ⟨Y, Matrix.ext fun i j => hY i j⟩

theorem up_trace (hk : 0 < k) (X : Block k (BoundedMatrixSequence d)) :
    matrixUltratrace (fun n => k * d n) (fun n => Nat.mul_pos hk (hd n)) U (up d U k X) =
      (∑ i, matrixUltratrace d hd U (down d U k X i i)) / k := by
  apply tendsto_nhds_unique (matrixSequenceUltratrace_tendsto
    (fun n => k * d n) (fun n => Nat.mul_pos hk (hd n)) U (flatten d k X))
  have h := (tendsto_finsetSum Finset.univ
    (fun i _ => matrixSequenceUltratrace_tendsto d hd U (X i i))).div_const (k : ℂ)
  apply h.congr'
  exact Eventually.of_forall fun n =>
    (matrixBlockFlatten_normalizedTrace k (d n)
      (CStarMatrix.ofMatrixStarAlgEquiv (onEntries (eval d n) X))).symm

include hd in
theorem up_congr (hk : 0 < k) {X Y : Block k (BoundedMatrixSequence d)}
    (h : down d U k X = down d U k Y) : up d U k X = up d U k Y := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (matrixUltratrace_faithful _ (fun n => Nat.mul_pos hk (hd n)) U _).mp
  rw [← map_star, ← map_mul, up_trace d hd U hk, map_mul, map_star, map_sub, h, sub_self, mul_zero]
  simp only [Matrix.zero_apply, matrixUltratrace_zero, Finset.sum_const_zero, zero_div]

/-- Finite amplification commutes with passing to tracial matrix limits, in
the direction needed for lifting matrix projections. -/
theorem quotient_hom (hk : 0 < k) :
    ∃ F : Block k (MatrixTracialQuotient d (U : Filter κ)) →⋆ₐ[ℂ]
        MatrixTracialQuotient (fun n => k * d n) (U : Filter κ),
      ∀ X, matrixUltratrace (fun n => k * d n) (fun n => Nat.mul_pos hk (hd n)) U (F X) =
        (∑ i, matrixUltratrace d hd U (X i i)) / k := by
  choose lift hl using (down_surjective (k := k) d U)
  let F : Block k (MatrixTracialQuotient d (U : Filter κ)) →⋆ₐ[ℂ]
      MatrixTracialQuotient (fun n => k * d n) (U : Filter κ) :=
    { toFun := fun X => up d U k (lift X)
      map_zero' := by rw [← map_zero (up d U k)]; apply up_congr d hd U hk; rw [hl,map_zero]
      map_one' := by rw [← map_one (up d U k)]; apply up_congr d hd U hk; rw [hl,map_one]
      map_mul' := by
        intro X Y
        rw [← map_mul]
        apply up_congr d hd U hk
        rw [hl, map_mul, hl, hl]
      map_add' := by
        intro X Y
        rw [← map_add]
        apply up_congr d hd U hk
        rw [hl, map_add, hl, hl]
      map_star' := by
        intro X
        rw [← map_star]
        apply up_congr d hd U hk
        rw [hl, map_star, hl]
      commutes' := by
        intro c
        rw [← (up d U k).commutes]
        apply up_congr d hd U hk
        rw [hl]
        exact ((down d U k).commutes c).symm }
  refine ⟨F, fun X => ?_⟩
  have ht := up_trace d hd U hk (lift X)
  rw [hl] at ht
  exact ht

end Amplify

/-- The trace is inherited from a unital embedding into a tracial
ultraproduct of full matrix algebras, with a free ultrafilter on ℕ. -/
def ConnesEmbeddable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] (τ : A → ℂ) : Prop :=
  ∃ (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ atTop ∧
    ∃ f : A →⋆ₐ[ℂ] MatrixTracialQuotient d (U : Filter ℕ),
      Function.Injective f ∧ ∀ x, matrixUltratrace d hd U (f x) = τ x

/-- The moment condition with all amplifications and a specified number
of projections. The matrix size is chosen after the tuple and error. -/
def AmplificationTest {A : Type*} [Ring A] [StarRing A] (τ : A → ℂ) (m : ℕ) : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ P : Fin m → Matrix (Fin k) (Fin k) A, (∀ i, IsStarProjection (P i)) →
    MatrixApproximable (fun i j => ((∑ l, τ ((P i * P j) l l)) / k).re)

theorem ConnesEmbeddable.test {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {τ : A → ℂ} (h : ConnesEmbeddable τ) (m : ℕ) : AmplificationTest τ m := by
  obtain ⟨d, hd, U, _, f, _, hf⟩ := h
  intro k hk P hP
  obtain ⟨F,hF⟩ := Amplify.quotient_hom d hd U hk
  let G := F.comp (Amplify.onEntries f)
  have ha := matrixQuotient_projection_moments_approximable
    (fun n => k * d n) (fun n => Nat.mul_pos hk (hd n)) U
    (fun i => G (P i)) (fun i => (hP i).map G)
  have he (i j : Fin m) :
      matrixUltratrace (fun n => k * d n) (fun n => Nat.mul_pos hk (hd n)) U
          (G (P i) * G (P j)) = (∑ l, τ ((P i * P j) l l)) / k := by
    rw [← map_mul]
    change matrixUltratrace _ _ U (F (Amplify.onEntries f (P i * P j))) = _
    rw [hF]
    simp only [Amplify.onEntries_apply, hf]
  simpa only [he] using ha

/-- Theorem 1.2, forward direction. No separability hypothesis is needed. -/
theorem connes_embeddable_five {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {τ : A → ℂ} (h : ConnesEmbeddable τ) : AmplificationTest τ 5 :=
  h.test 5

end SynchronousBinary.Tsirelson
