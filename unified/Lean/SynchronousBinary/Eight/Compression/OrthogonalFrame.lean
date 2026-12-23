import SynchronousBinary.Matrix.Projections.MatrixFrameEquiv

/-! Constructing a complete matrix frame from orthogonal ranges, and doubling
it with the actual pairing of positive and negative supports. -/
noncomputable section
namespace SynchronousBinary.MatrixFrame
variable {A I : Type*} [Ring A] [StarRing A] [Fintype I] [DecidableEq I]

lemma gram_of_orthogonal_ranges (L : A) (W : I → A)
    (hWL : ∀ i, W i*L=W i) (hi : ∀ i, star (W i)*W i=L)
    (horth : ∀ i j, i≠j → (W i*star (W i))*(W j*star (W j))=0) :
    ∀ i j, star (W i)*W j=if i=j then L else 0 := by
  have hF (i : I) : (W i*star (W i))*W i=W i := by rw [mul_assoc,hi,hWL]
  have hsF (i : I) : star (W i)*(W i*star (W i))=star (W i) := by
    simpa only [star_mul,star_star] using congrArg star (hF i)
  intro i j
  split_ifs with hij
  · subst j; exact hi i
  · calc
      _=(star (W i)*(W i*star (W i)))*((W j*star (W j))*W j) := by rw [hsF,hF]
      _=star (W i)*((W i*star (W i))*(W j*star (W j)))*W j := by noncomm_ring
      _=0 := by rw [horth i j hij,mul_zero,zero_mul]

theorem double_frame (L E F V : A) (hE : IsStarProjection E)
    (hEF : E*F=0) (hEFone : E+F=1)
    (hVi : star V*V=E) (hVf : V*star V=F) (hVE : V*E=V)
    (W : I → A) (hWL : ∀ i, W i*L=W i) (hEW : ∀ i, E*W i=W i)
    (hgram : ∀ i j, star (W i)*W j=if i=j then L else 0)
    (hsum : (∑ i, W i*star (W i))=E) :
    let D : I ⊕ I → A := Sum.elim W (fun i => V*W i)
    (∀ i, D i*L=D i) ∧
    (∀ i j, star (D i)*D j=if i=j then L else 0) ∧
    (∑ i, D i*star (D i))=1 := by
  have hsE (i : I) : star (W i)*E=star (W i) := by
    simpa only [star_mul,hE.isSelfAdjoint.star_eq] using congrArg star (hEW i)
  have hFV : F*V=V := by rw [←hVf,mul_assoc,hVi,hVE]
  have hcross (i j : I) : star (W i)*(V*W j)=0 := by
    calc
      _=(star (W i)*E)*(F*V)*W j := by rw [hsE,hFV,mul_assoc]
      _=star (W i)*(E*F)*V*W j := by noncomm_ring
      _=0 := by rw [hEF,mul_zero,zero_mul,zero_mul]
  have hcross' (i j : I) : star (V*W i)*W j=0 := by
    simpa only [star_mul,star_star,star_zero] using congrArg star (hcross j i)
  refine ⟨?_,?_,?_⟩
  · intro i; cases i with
    | inl i => exact hWL i
    | inr i => change V*W i*L=V*W i; rw [mul_assoc,hWL]
  · intro i j; cases i <;> cases j
    · simpa only [Sum.elim_inl,Sum.inl.injEq] using hgram _ _
    · simpa only [Sum.elim_inl,Sum.elim_inr,Sum.inl_ne_inr,if_false] using hcross _ _
    · simpa only [Sum.elim_inl,Sum.elim_inr,Sum.inr_ne_inl,if_false] using hcross' _ _
    · simp only [Sum.elim_inr,Sum.inr.injEq,star_mul]
      rw [mul_assoc,←mul_assoc (star V),hVi,hEW]
      exact hgram _ _
  · change (∑ i : I ⊕ I, Sum.elim W (fun i => V*W i) i*star (Sum.elim W (fun i => V*W i) i))=1
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,star_mul]
    have hvsum : (∑ i, V*W i*(star (W i)*star V))=F := by
      calc
        _=V*(∑ i, W i*star (W i))*star V := by simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
        _=F := by rw [hsum,hVE,hVf]
    rw [hsum,hvsum,hEFone]

end SynchronousBinary.MatrixFrame
