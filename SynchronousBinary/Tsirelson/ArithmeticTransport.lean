import SynchronousBinary.Tsirelson.ArithmeticLift

/-! At a generic point, simultaneous polynomial identities hold at every
valid specialization after removing the finitely many denominators. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.GapChart

variable {κ : Type*} {T : GapChart κ} {z : GapVector} {x y : ℝ}
  {f g : SampleFunction ℝ}

theorem IsGeneric.sample_zero (hg : T.IsGeneric z)
    {P : MvPolynomial (Fin 8 ⊕ FunctionIndex κ) ℚ}
    (he : MvPolynomial.aeval (Sum.elim (invGaps z) (T.normalized z)) P = 0)
    {p : LengthVector} {H : ℝ} {E : GapPolynomial} (hs : T.sample E p H) :
    T.jointEval p H P = 0 := by
  have eq := hg P he (selectedVector p H) hs.2.2.2 H
  have hp : (fun i => H / selectedVector p H i) = fun i => (p i : ℝ) := by
    funext i
    unfold selectedVector
    rw [div_div_cancel₀ hs.2.1.ne']
  rw [hp] at eq
  exact eq

theorem sample_mul {p : LengthVector} {H : ℝ} {E F : GapPolynomial}
    (h : T.sample (E*F) p H) : T.sample E p H ∧ T.sample F p H := by
  obtain ⟨hp,hH,he,hs⟩ := h
  rw [map_mul,mul_ne_zero_iff] at he
  exact ⟨⟨hp,hH,he.1,hs⟩,⟨hp,hH,he.2,hs⟩⟩

private theorem joint_rename (T : GapChart κ) (p : LengthVector) (H : ℝ)
    (Q : GapPolynomial) :
    T.jointEval p H (MvPolynomial.rename Sum.inl Q) = (evalAt p Q : ℝ) := by
  suffices (T.jointEval p H).toRingHom.comp (MvPolynomial.rename Sum.inl).toRingHom =
      (algebraMap ℚ ℝ).comp (evalAt p) by
    exact DFunLike.congr_fun this Q
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [evalAt,jointEval]
  · intro i
    simp [evalAt,jointEval]

theorem Lifts.eq_samples (h : T.Lifts z x f) (k : T.Lifts z y g)
    (hg : T.IsGeneric z) (he : x = y) :
    ∃ E : GapPolynomial, E ≠ 0 ∧ ∀ p H, T.sample E p H → f p H = g p H := by
  obtain ⟨Q,P,hQ,hP,h⟩ := h
  obtain ⟨W,V,hW,hV,k⟩ := k
  let ρ : GapPolynomial →ₐ[ℚ] MvPolynomial (Fin 8 ⊕ FunctionIndex κ) ℚ :=
    MvPolynomial.rename Sum.inl
  let a := MvPolynomial.aeval (R := ℚ) (Sum.elim (invGaps z) (T.normalized z))
  have ha : a.toRingHom.comp ρ.toRingHom = evReal (invGaps z) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [a,ρ,evReal]
    · intro i; simp [a,ρ,evReal]
  have hρ (A : GapPolynomial) : a (ρ A) = evReal (invGaps z) A := DFunLike.congr_fun ha A
  have eq : a (P * ρ W - V * ρ Q) = 0 := by
    change a P = _ at hP
    change a V = _ at hV
    rw [map_sub,map_mul,map_mul,hρ,hρ,hP,hV,he]
    ring
  refine ⟨Q*W,mul_ne_zero (fun e => hQ (by rw [e,map_zero]))
    (fun e => hW (by rw [e,map_zero])),?_⟩
  intro p H hs
  obtain ⟨hq,hw⟩ := sample_mul hs
  have er := hg.sample_zero eq hs
  unfold ρ at er
  rw [map_sub,map_mul,map_mul,joint_rename,joint_rename,h _ _ hq,k _ _ hw] at er
  have hm : (evalAt p Q : ℝ) * (evalAt p W : ℝ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hq.2.2.1) (by exact_mod_cast hw.2.2.1)
  apply mul_right_cancel₀ hm
  linarith only [er]

end SynchronousBinary.Tsirelson.Word.GapChart
