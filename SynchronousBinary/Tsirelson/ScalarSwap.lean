import SynchronousBinary.Tsirelson.ScalarRealization

/-! ## Reciprocal partial traces in both classes -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace
open Matrix
variable {J : Type} [Fintype J] [DecidableEq J] {κ : ℝ}

lemma amplified_column {N T : Model} (P : Matrix J J N.A) (p : Solution N κ P)
    (φ : Matrix J J N.A →⋆ₐ[ℂ] T.A)
    (diag : ∀ X, (Fintype.card J : ℂ) * T.τ (φ X) = ∑ i, N.τ (X i i))
    (o : J) :
    ∃ V : J → T.A, (∑ i, X V i) = κ • φ (single o o 1) ∧
      (∑ i, Y V i) = φ P ∧ (∀ i, V i * φ P = V i) ∧
      (∀ i, Fintype.card J * T.real (X V i) = N.real (P i i)) ∧
      (∀ i j, Fintype.card J * T.real (X V i * X V j) = N.real (P i i * P j j)) ∧
      (∀ i j, Fintype.card J * T.real (Y V i * Y V j) = N.real (P i j * P j i)) := by
  let V := fun i => star (φ (matrixArm P o i))
  have inner (i j) : V i * star (V j) = φ (single o o (P i j)) := by
    simp only [V,star_star,← map_star,← map_mul,arm_inner P o p.1]
  have xx (i) : X V i = φ (single o o (P i i)) := inner i i
  have tr (a : N.A) : Fintype.card J * T.real (φ (single o o a)) = N.real a := by
    have h := congrArg Complex.re (diag (single o o a))
    simpa [single,apply_ite] using h
  have sy : (∑ i, Y V i) = φ P := by
    simp only [Y,V,star_star,← map_star,← map_mul,← map_sum,arm_outer P o p.1]
  refine ⟨V,?_,sy,Frame.column_support _ _ (p.1.map φ) sy,fun i => (congrArg
    (fun x => Fintype.card J * T.real x) (xx i)).trans (tr _),?_,?_⟩
  · have h : (∑ i, single o o (P i i)) = single o o (∑ i, P i i) :=
      (map_sum (singleAddMonoidHom o o) (fun i => P i i) Finset.univ).symm
    simp only [xx,← map_sum,h,p.2,← smul_single]
    exact real_smul φ.toNonUnitalStarAlgHom _ _
  · intro i j
    rw [xx,xx,← map_mul,single_mul_single_same,tr]
  · intro i j
    rw [(trace_moments T.real T.cyc V i j).2.2,blocks,blocks,inner,inner,
      ← map_mul,single_mul_single_same,tr]

def Swapped {N T : Model} (κ : ℝ) (P : Matrix J J N.A) (Q : Matrix J J T.A) : Prop :=
  (∀ i, T.real (Q i i) = N.real (P i i) / κ^2) ∧
  (∀ i j, T.real (Q i i * Q j j) = N.real (P i j * P j i) / κ^3) ∧
  (∀ i j, T.real (Q i j * Q j i) = N.real (P i i * P j j) / κ^3)

/-- Reciprocal projections, with all the ordered quadratic moments. -/
theorem reciprocal {C : Model → Prop} (corners : HasCorners C) (amp : HasAmplifications C)
    {N : Model} (hn : C N) (o : J) (P : Matrix J J N.A) (p : Solution N κ P)
    (hk : 0 < κ) :
    ∃ (T : Model) (Q : Matrix J J T.A), C T ∧ Solution T κ⁻¹ Q ∧
      Swapped (N:=N) (T:=T) κ P Q := by
  obtain ⟨T,φ,t,diag⟩ := amplify amp hn J o
  obtain ⟨V,sx,sy,init,lin,xx,yy⟩ := amplified_column P p φ diag o
  let E := φ (single o o 1)
  have ep : IsStarProjection E := by
    have h : IsStarProjection (single o o 1 : Matrix J J N.A) := by
      constructor
      · change single o o 1 * single o o 1 = _
        rw [single_mul_single_same,one_mul]
      · change (single o o 1 : Matrix J J N.A)ᴴ = _
        rw [conjTranspose_single,star_one]
    exact h.map φ
  have mass : Fintype.card J * T.real (φ P) = κ := by
    have h := diag P
    rw [← map_sum,p.2,← Complex.coe_smul,map_smul,N.unit,smul_eq_mul,mul_one] at h
    change (Fintype.card J:ℝ) * (T.τ (φ P)).re = κ
    simpa using congrArg Complex.re h
  have pos : 0 < T.real (φ P) :=
    pos_of_mul_pos_right (mass.symm ▸ hk) (by positivity)
  let W := swap κ V
  have hp := p.1.map φ
  obtain ⟨S,s,⟨f⟩⟩ := corners T t _ hp pos
  obtain ⟨sX,sY⟩ := swap_sums hk V _ E sx sy
  obtain ⟨qw,sw⟩ := projection_of_column W _ _ _ (Frame.column_support W _ ep sY) sX sY
  have support (i j) : φ P * blocks W i j * φ P = blocks W i j := by
    have right (i) : star (W i)*φ P = star (W i) := by
      simp only [W,swap,star_smul,star_trivial,star_star,smul_mul_assoc,init]
    have left : φ P * W i = W i := by
      simpa only [star_mul,hp.isSelfAdjoint.star_eq,star_star] using congrArg star (right i)
    rw [blocks,← mul_assoc,left,mul_assoc,right]
  obtain ⟨Q,q,sq,hQ⟩ := pull_projection f.incl f.inj _ f.unit f.onto _ qw support sw
  have scaled (x) : S.real x = (Fintype.card J * T.real (f.incl x)) / κ := by
    rw [f.real_trace hp,← mul_assoc,mass,mul_div_cancel_left₀ _ hk.ne']
  refine ⟨S,Q,s,⟨q,sq⟩,?_,?_,?_⟩
  · intro i
    rw [scaled,hQ,← lin, mul_div_assoc,mul_div_assoc]
    exact congrArg (_ * ·) (swap_scores hk T.real T.cyc V i i).2.2
  · intro i j
    rw [scaled,map_mul,hQ,hQ,← yy,mul_div_assoc,mul_div_assoc]
    exact congrArg (_ * ·) (swap_scores hk T.real T.cyc V i j).1
  · intro i j
    rw [scaled,map_mul,hQ,hQ,← (trace_moments T.real T.cyc W i j).2.2,← xx,
      mul_div_assoc,mul_div_assoc]
    exact congrArg (_ * ·) (swap_scores hk T.real T.cyc V i j).2.1

end SynchronousBinary.Tsirelson.ScalarTrace
