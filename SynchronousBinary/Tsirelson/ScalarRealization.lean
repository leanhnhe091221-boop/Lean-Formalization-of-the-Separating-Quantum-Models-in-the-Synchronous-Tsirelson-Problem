import SynchronousBinary.Tsirelson.ScalarModel
import SynchronousBinary.Tsirelson.ScalarFinite

/-! ## The two directions of Lemma 8.1 with preservation of models -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace
set_option synthInstance.maxHeartbeats 160000
variable {I J : Type} {c : I → ℝ} {H η r : ℝ}
  [Fintype (Lower c H)] [Fintype (TopWord c H)]
  {C : Model → Prop}

theorem amplify (amp : HasAmplifications C) {N : Model} (hn : C N)
    (J : Type) [Fintype J] [DecidableEq J] (o : J) :
    ∃ (T : Model) (φ : Matrix J J N.A →⋆ₐ[ℂ] T.A), C T ∧
      ∀ X, (Fintype.card J : ℂ) * T.τ (φ X) = ∑ i, N.τ (X i i) := by
  let β := Fintype.equivFin J
  have k := Fintype.card_pos_iff.mpr (show Nonempty J from ⟨o⟩)
  obtain ⟨T,f,t,tr⟩ := amp N hn _ k
  refine ⟨T,f.comp (MatrixFrame.reindexStar β).toStarAlgHom,t,fun X => ?_⟩
  exact (tr _).trans (MatrixFrame.reindexStar_diagonal_sum β N.τ X)

variable [Fintype I] [DecidableEq I]
def target (c : I → ℝ) (H η r : ℝ) [Fintype (Lower c H)] :=
  r^2 * ((∑ u : Lower c H, cost c u.val) + η * H)

def costTrace (N : Model) (c : I → ℝ) (P : Matrix (Option I) (Option I) N.A) :=
  ∑ i, c i * N.real (P (some i) (some i))

def Solution [Fintype J] (N : Model) (κ : ℝ) (Q : Matrix J J N.A) : Prop :=
  IsStarProjection Q ∧ (∑ i, Q i i) = κ • (1 : N.A)

theorem boundary (corners : HasCorners C) {N : Model} (hn : C N)
    (F : Frame c H η N.A) (he : 0 < N.real F.e) :
    ∃ (T : Model) (f : CornerView N T F.e) (Q : Matrix (TopWord c H) (TopWord c H) T.A),
      C T ∧ Solution T η Q ∧ ∀ u v, f.incl (Q u v) = F.Q u v := by
  obtain ⟨T,t,⟨f⟩⟩ := corners N hn _ F.ep he
  obtain ⟨Q,q,s,h⟩ := pull_projection f.incl f.inj _ f.unit f.onto F.Q F.Q_projection
    F.Q_corner F.Q_trace
  exact ⟨T,f,Q,t,⟨q,s⟩,h⟩

theorem model_lift (corners : HasCorners C) {N : Model} (hn : C N) (F : Frame c H η N.A)
    (he : 0 < N.real F.e) (hr : r * (Fintype.card (Lower c H) + η) = 1) (rp : 0 < r) :
    ∃ (T : Model) (f : CornerView N T F.p) (P : Matrix (Option I) (Option I) T.A),
      C T ∧ Solution T (1-r) P ∧ costTrace T c P = target c H η r ∧
      ∀ i j, f.incl (P i j) = F.P r i j := by
  have root : r * N.real F.p = N.real F.e := by
    rw [F.trace_mass N.real N.cyc,← mul_assoc,hr,one_mul]
  have hp : 0 < N.real F.p := pos_of_mul_pos_right (root.symm ▸ he) rp.le
  obtain ⟨T,t,⟨f⟩⟩ := corners N hn _ F.pp hp
  obtain ⟨proj,diag⟩ := F.lift rp hr
  obtain ⟨P,p,s,eq⟩ := pull_projection f.incl f.inj _ f.unit f.onto (F.P r) proj
    (F.P_corner r) diag
  let σ := (N.real F.e)⁻¹ • N.real
  have cyc (a b) : σ (a*b) = σ (b*a) := by
    simp only [σ,LinearMap.smul_apply,N.cyc a b]
  have one : σ F.e = 1 := inv_mul_cancel₀ he.ne'
  have scale (i j) : (r • σ) (F.P r i j) = T.real (P i j) := by
    rw [← eq]
    simp only [σ,LinearMap.smul_apply,smul_eq_mul,f.real_trace F.pp,← root]
    field_simp
  refine ⟨T,f,P,t,⟨p,s⟩,?_,eq⟩
  simpa only [scale,costTrace,target] using F.attains σ cyc one rp

theorem model_frame (amp : HasAmplifications C) {N : Model} (hn : C N)
    (hc : ∀ i, 0 < c i) (hH : 0 < H) (hη : 0 < η)
    (Q : Matrix (TopWord c H) (TopWord c H) N.A) (q : Solution N η Q) :
    ∃ (T : Model) (F : Frame c H η T.A)
      (φ : Matrix (Node c H) (Node c H) N.A →⋆ₐ[ℂ] T.A),
      C T ∧ 0 < T.real F.e ∧
      (∀ X, (Fintype.card (Node c H) : ℂ) * T.τ (φ X) = ∑ i, N.τ (X i i)) ∧
      ∀ u v, F.Q u v = φ (Matrix.single (rootNode c hH) (rootNode c hH) (Q u v)) := by
  let o := rootNode c hH
  obtain ⟨T,φ,t,diag⟩ := amplify amp hn (Node c H) o
  let R := canonicalFrame hc hH hη Q q.1 q.2
  let F := R.map φ.toNonUnitalStarAlgHom
  have te : (Fintype.card (Node c H) : ℂ) * T.τ F.e = 1 := by
    change _ * T.τ (φ (Matrix.single o o 1)) = 1
    rw [diag]
    simp [Matrix.single,apply_ite,N.unit]
  refine ⟨T,F,φ,t,?_,diag,fun u v => ?_⟩
  · have h := congrArg Complex.re te
    simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,
      Complex.one_re] at h
    exact pos_of_mul_pos_right (h.symm ▸ zero_lt_one) (by positivity)
  · exact (R.map_Q φ.toNonUnitalStarAlgHom u v).trans
      (congrArg φ (canonical_top hc hH hη Q q.1 q.2 u v))

/-- The bound is attained in a class closed under the two operations
exactly when the projection problem on boundary words is feasible there. -/
theorem minimizing_face (corners : HasCorners C) (amp : HasAmplifications C)
    (hc : ∀ i, 0 < c i) (hH : 0 < H) (hη : 0 < η)
    (hr : r * (Fintype.card (Lower c H) + η) = 1) (rp : 0 < r) :
    (∃ (N : Model) (P : Matrix (Option I) (Option I) N.A),
      C N ∧ Solution N (1-r) P ∧ costTrace N c P = target c H η r) ↔
    (∃ (N : Model) (Q : Matrix (TopWord c H) (TopWord c H) N.A),
      C N ∧ Solution N η Q) := by
  constructor
  · rintro ⟨N,P,hn,p,eq⟩
    obtain ⟨F,_,he,_⟩ := extract_finite_projection N.M N.τ N.unit N.tr N.faithful
      c hc H η r hH hη hr rp P p.1 p.2 eq
    obtain ⟨T,_,Q,t,q,_⟩ := boundary corners hn F (show 0 < (N.τ F.e).re from he.symm ▸ rp)
    exact ⟨T,Q,t,q⟩
  · rintro ⟨N,Q,hn,q⟩
    obtain ⟨T,F,_,t,he,_,_⟩ := model_frame amp hn hc hH hη Q q
    obtain ⟨S,_,P,s,p,eq,_⟩ := model_lift corners t F he hr rp
    exact ⟨S,P,s,p,eq⟩

end SynchronousBinary.Tsirelson.ScalarTrace
