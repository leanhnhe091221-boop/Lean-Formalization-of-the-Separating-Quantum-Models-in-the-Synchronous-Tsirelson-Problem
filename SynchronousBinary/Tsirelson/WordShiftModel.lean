import SynchronousBinary.Tsirelson.ScalarModel
import SynchronousBinary.Tsirelson.CentralCut
import SynchronousBinary.Tsirelson.EmbeddingNested

/-! The amplification tests are preserved by the two operations on
tracial word frames. In particular the outer trial corner need not
occupy the whole amplified algebra. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace
open scoped ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000

def Tested (m : ℕ) (N : Model) : Prop := AmplificationTest N.τ m

variable {m : ℕ} {N T : Model}

theorem CornerView.tested {p : N.A} (V : CornerView N T p) (hp : IsStarProjection p)
    (ht : 0 < N.real p) (ha : Tested m N) : Tested m T := by
  intro k hk P hP
  let E : Amplify.Block k N.A := Matrix.diagonal (fun _ => p)
  have hE : IsStarProjection E := by
    apply isStarProjection_iff'.mpr
    constructor
    · simp [E,Matrix.diagonal_mul_diagonal,hp.isIdempotentElem.eq]
    · simp [E,Matrix.star_eq_conjTranspose,hp.isSelfAdjoint.star_eq]
  let w := N.real p
  have hw : 0 < w := ht
  have hn : N.τ p = (w:ℂ) :=
    Complex.ext rfl (Complex.nonneg_iff.mp (N.τ.map_nonneg hp.nonneg)).2.symm
  have htr : N.τ E.trace = (((k:ℝ) * w : ℝ) : ℂ) := by
    unfold Matrix.trace Matrix.diag
    rw [map_sum]
    simp [E,hn]
  let Y (i) : Amplify.Block k N.A := fun a b => V.incl (P i a b)
  have hmul (i j a b) : (Y i * Y j) a b = V.incl ((P i * P j) a b) := by
    simp only [Y,Matrix.mul_apply,map_sum,map_mul]
  have hy (i) : IsStarProjection (Y i) := by
    constructor
    · change Y i * Y i = Y i
      apply Matrix.ext
      intro a b
      rw [hmul,(hP i).isIdempotentElem.eq]
    · change star (Y i) = Y i
      apply Matrix.ext
      intro a b
      rw [Matrix.star_apply]
      change star (V.incl (P i b a)) = _
      rw [← map_star,← Matrix.star_apply,(hP i).isSelfAdjoint.star_eq]
  have hs (i) : Y i * E = Y i := by
    apply Matrix.ext
    intro a b
    rw [show (Y i * E) a b = Y i a b * p from Matrix.mul_diagonal _ _ _ _]
    change V.incl (P i a b) * p = V.incl (P i a b)
    exact (congrArg (V.incl (P i a b) * ·) V.unit.symm).trans (by rw [← map_mul,mul_one])
  have h := AmplificationTest.corner N.τ.toLinearMap N.unit ha hk E hE (by positivity)
    htr Y hy hs
  convert h using 1
  funext i j
  change _ = (N.τ (Y i * Y j).trace).re / _
  unfold Matrix.trace Matrix.diag
  rw [map_sum]
  simp only [hmul,V.trace,hn, ← Finset.mul_sum, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.div_natCast_re]
  field_simp

theorem tested_corners (m : ℕ) : HasCorners (Tested m) := by
  intro N h p hp ht
  obtain ⟨T,_,⟨V⟩⟩ := tracial_corners N trivial p hp ht
  exact ⟨T,V.tested hp ht h,⟨V⟩⟩

abbrev Model.space (X : Model) : Restricted.Space := ⟨X.H,X.M,X.τ,X.unit,X.tr⟩

theorem tested_map {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] {σ : A → ℂ} {τ : B → ℂ}
    (ha : AmplificationTest σ m) (φ : B →⋆ₐ[ℂ] A)
    (hφ : ∀ x, σ (φ x) = τ x) : AmplificationTest τ m := by
  intro k hk P hp
  let G := Amplify.onEntries (k:=k) φ
  have h := ha k hk (fun i => G (P i)) (fun i => (hp i).map G)
  simpa only [G,← map_mul,Amplify.onEntries_apply,hφ] using h

theorem tested_amplifications (m : ℕ) : HasAmplifications (Tested m) := by
  intro N ha k hk
  obtain ⟨G,gn,gi,gc,V,θ,q,h1,tr,faithful,normal,_,diag⟩ :=
    amplification_model N.M N.τ N.unit N.tr N.faithful N.normal k hk
  let T : Model := ⟨G,V,θ,h1,tr,faithful,normal⟩
  refine ⟨T,q.symm.toStarAlgHom,?_,fun X => ?_⟩
  · have hb := N.space.amp_test k hk ha
    let φ := (N.space.matrixEquiv k hk).toStarAlgHom.comp q.toStarAlgHom
    apply tested_map hb φ
    intro x
    change (N.space.amp k hk).tr (N.space.matrixEquiv k hk (q x)) = θ x
    rw [Restricted.Space.matrix_trace]
    exact (div_eq_iff (by exact_mod_cast hk.ne' : (k:ℂ) ≠ 0)).mpr
      ((diag x).symm.trans (mul_comm _ _))
  · change (k : ℂ) * θ (q.symm X) = ∑ i, N.τ (X i i)
    simpa only [q.apply_symm_apply] using diag (q.symm X)

end SynchronousBinary.Tsirelson.ScalarTrace
