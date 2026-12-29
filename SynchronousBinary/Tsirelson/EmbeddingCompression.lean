import SynchronousBinary.Tsirelson.EmbeddingOrientationConj
import SynchronousBinary.MatrixFrameQuotientTrace
import SynchronousBinary.MatrixQuotientEventualEquality
import SynchronousBinary.MatrixQuotientProjectionLifting
import SynchronousBinary.ProjectionCornerMatrices

/-! §17. A nonzero projection in a tracial matrix ultraproduct cuts out
another tracial matrix ultraproduct. No rationality assumption on the
trace is needed. The matrix sizes are the ranks of the lifted projections
on a set in the ultrafilter. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000

namespace SynchronousBinary.Tsirelson.Compression
open MatrixAnalysis Matrix Filter
open _root_.SynchronousBinary.Tsirelson.Orientation
open scoped Topology Matrix.Norms.L2Operator

structure Model (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) (U : Ultrafilter ℕ) (P : MQ d U) where
  ranks : ℕ → ℕ
  positive : ∀ n, 0 < ranks n
  incl : MQ ranks U →⋆ₙₐ[ℂ] MQ d U
  unit : incl 1 = P
  inj : Function.Injective incl
  onto : ∀ x, P * x * P = x → ∃ y, incl y = x
  trace : ∀ y, matrixUltratrace d hd U (incl y) =
    matrixUltratrace d hd U P * matrixUltratrace ranks positive U y

private theorem descend {X Y Z : Type*} [Ring X] [StarRing X] [Algebra ℂ X]
    [Ring Y] [StarRing Y] [Algebra ℂ Y] [Ring Z] [StarRing Z] [Algebra ℂ Z]
    (f : X →⋆ₙₐ[ℂ] Y) (q : X →⋆ₐ[ℂ] Z) (hs : Function.Surjective q)
    (hk : ∀ x, f x = 0 ↔ q x = 0) :
    ∃ g : Z →⋆ₙₐ[ℂ] Y, Function.Injective g ∧ ∀ x, g (q x) = f x := by
  choose r hr using hs
  have he (a b : X) : f a = f b ↔ q a = q b := by
    simpa only [map_sub, sub_eq_zero] using hk (a-b)
  have h (a : X) : f (r (q a)) = f a := (he _ _).mpr (hr _)
  let g : Z →⋆ₙₐ[ℂ] Y := {
    toFun := fun z => f (r z)
    map_zero' := (hk _).mpr (hr _)
    map_add' := fun a b => by rw [← map_add]; exact (he _ _).mpr (by rw [hr,map_add,hr,hr])
    map_mul' := fun a b => by rw [← map_mul]; exact (he _ _).mpr (by rw [hr,map_mul,hr,hr])
    map_smul' := fun c a => by
      change f (r (c • a)) = c • f (r a)
      rw [←map_smul]
      exact (he _ _).mpr (by rw [hr,map_smul,hr])
    map_star' := fun a => by rw [← map_star]; exact (he _ _).mpr (by rw [hr,map_star,hr]) }
  refine ⟨g,?_,h⟩
  intro a b hab
  simpa only [hr] using (he (r a) (r b)).mp hab

variable {d r : ℕ → ℕ} {U : Ultrafilter ℕ}
    (F : (n : ℕ) → Matrix (Fin (d n)) (Fin (r n)) ℂ) (hF : ∀ n, (F n)ᴴ * F n = 1)

private def extendSeq : BoundedMatrixSequence r →⋆ₙₐ[ℂ] BoundedMatrixSequence d where
  toFun := matrixFrameSequenceLift r d F hF
  map_zero' := map_zero _
  map_add' := map_add _
  map_mul' := matrixFrameSequenceLift_mul r d F hF
  map_smul' := map_smul _
  map_star' := matrixFrameSequenceLift_star r d F hF

private theorem lift_compress (X : BoundedMatrixSequence d) :
    extendSeq F hF (matrixFrameSequenceCompression r d F hF X) =
      extendSeq F hF 1 * X * extendSeq F hF 1 := by
  apply Subtype.ext
  funext n
  change matrixFrameLift (F n) ((F n)ᴴ * X.val n * F n) =
    matrixFrameLift (F n) 1 * X.val n * matrixFrameLift (F n) 1
  simp only [matrixFrameLift, Matrix.mul_one, Matrix.mul_assoc]

private theorem trace_lift (hd : ∀ n, 0 < d n) (hr : ∀ n, 0 < r n)
    (U : Ultrafilter ℕ) (X : BoundedMatrixSequence r) :
    matrixSequenceUltratrace d U (extendSeq F hF X) =
      matrixSequenceUltratrace d U (extendSeq F hF 1) * matrixSequenceUltratrace r U X := by
  apply tendsto_nhds_unique (matrixSequenceUltratrace_tendsto d hd U _)
  apply ((matrixSequenceUltratrace_tendsto d hd U (extendSeq F hF 1)).mul
    (matrixSequenceUltratrace_tendsto r hr U X)).congr
  intro n
  change normalizedTrace (matrixFrameLift (F n) 1) * normalizedTrace (X.val n) =
    normalizedTrace (matrixFrameLift (F n) (X.val n))
  rw [matrixFrameLift_normalizedTrace (hr n) (hd n) _ (hF n),
    matrixFrameLift_normalizedTrace (hr n) (hd n) _ (hF n)]
  let : NeZero (r n) := ⟨(hr n).ne'⟩
  simp

private theorem from_frame (hd : ∀ n, 0 < d n) (hr : ∀ n, 0 < r n)
    (P : MQ d U) (hu : matrixQuotientMk d (U : Filter ℕ) (extendSeq F hF 1) = P)
    (hn : matrixUltratrace d hd U P ≠ 0) : Nonempty (Model d hd U P) := by
  let f := (matrixQuotientStarAlgHom d (U : Filter ℕ)).toNonUnitalStarAlgHom.comp (extendSeq F hF)
  let q := matrixQuotientStarAlgHom r (U : Filter ℕ)
  have ht (X) : matrixUltratrace d hd U (f X) =
      matrixUltratrace d hd U P * matrixUltratrace r hr U (q X) := by
    rw [←hu]
    exact trace_lift F hF hd hr U X
  have hk (X) : f X = 0 ↔ q X = 0 := by
    rw [←matrixUltratrace_faithful d hd U, ←matrixUltratrace_faithful r hr U,
      ←map_star, ←map_mul, ht, map_mul, map_star, mul_eq_zero, or_iff_right hn]
  obtain ⟨g,hg,he⟩ := descend f q (matrixQuotientMk_surjective _ _) hk
  have h1 : g 1 = P := by rw [←map_one q,he]; exact hu
  refine ⟨⟨r,hr,g,h1,hg,?_,?_⟩⟩
  · intro x hx
    obtain ⟨X,hX⟩ := matrixQuotientMk_surjective d (U : Filter ℕ) x
    refine ⟨q (matrixFrameSequenceCompression r d F hF X),?_⟩
    rw [he]
    change matrixQuotientMk d (U : Filter ℕ)
      (extendSeq F hF (matrixFrameSequenceCompression r d F hF X)) = x
    rw [lift_compress,map_mul,map_mul,hu,hX,hx]
  · intro y
    obtain ⟨X,hX⟩ := matrixQuotientMk_surjective r (U : Filter ℕ) y
    change q X = y at hX
    rw [←hX,he,ht]

theorem corner_model (hd : ∀ n, 0 < d n) {P : MQ d U} (hp : IsStarProjection P)
    (hn : matrixUltratrace d hd U P ≠ 0) : Nonempty (Model d hd U P) := by
  obtain ⟨E,hE,hP⟩ := matrixQuotient_projection_lift d (U : Filter ℕ) P hp
  have hne : ∀ᶠ n in (U : Filter ℕ), E.val n ≠ 0 := by
    change {n | E.val n = 0}ᶜ ∈ U
    apply Ultrafilter.compl_mem_iff_notMem.mpr
    intro hz
    have he := matrixQuotientMk_eq_of_eventually_eq d (U : Filter ℕ) E 0 hz
    rw [hP,map_zero] at he
    exact hn (by rw [he,matrixUltratrace_zero])
  have frames (n : ℕ) : ∃ r : ℕ, 0 < r ∧ ∃ F : Matrix (Fin (d n)) (Fin r) ℂ,
      Fᴴ * F = 1 ∧ (E.val n ≠ 0 → F * Fᴴ = E.val n) := by
    by_cases h : E.val n = 0
    · exact ⟨d n,hd n,1,by simp,fun nh => (nh h).elim⟩
    obtain ⟨r,hr,F,hi,hf,_⟩ := exists_projection_frame (hE n) h
    exact ⟨r,hr,F,hi,fun _ => hf⟩
  choose r hr F hF he using frames
  apply from_frame F hF hd hr P _ hn
  rw [←hP]
  apply matrixQuotientMk_eq_of_eventually_eq
  filter_upwards [hne] with n hn'
  change matrixFrameLift (F n) 1 = E.val n
  rw [matrixFrameLift,Matrix.mul_one,he n hn']

end SynchronousBinary.Tsirelson.Compression
