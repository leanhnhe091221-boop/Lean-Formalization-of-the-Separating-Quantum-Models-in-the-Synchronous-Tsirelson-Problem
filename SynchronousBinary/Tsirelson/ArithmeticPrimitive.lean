import SynchronousBinary.Tsirelson.ArithmeticMinpoly
import SynchronousBinary.Tsirelson.GapIndependentDegree

/-! The primitive equation obtained by clearing a homogeneous common
denominator in the minimal polynomial over the field of seven ratios. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Polynomial

private theorem eval_scaled_coefficients {p q : ℝ[X]} {D : ℕ}
    (hp : p.natDegree = D) (hq : q.natDegree = D)
    {b θ : ℝ} (h : ∀ j, p.coeff j = b^(D-j) * q.coeff j) :
    p.eval (b * θ) = b^D * q.eval θ := by
  have hm := p.as_sum_range_C_mul_X_pow
  have hn := q.as_sum_range_C_mul_X_pow
  rw [hp] at hm
  rw [hq] at hn
  conv_lhs => rw [hm]
  conv_rhs => rw [hn]
  rw [eval_finsetSum,eval_finsetSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  simp only [eval_mul,eval_C,eval_pow,eval_X,h,mul_pow]
  calc
    _ = b^(D-i) * b^i * (q.coeff i * θ^i) := by ring
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel hi']

private theorem integer_equation {z : GapVector} (hz : z 7 ≠ 0)
    {q : Polynomial (relativeField z)} (hq : q.Monic)
    (θ : ℝ) (he : aeval θ q = 0) :
    ∃ (G : Polynomial IntGapPolynomial) (w : ℕ) (B : IntGapPolynomial),
      let b := evalZ (invGaps z) B
      G.Monic ∧ G.natDegree = q.natDegree ∧ b ≠ 0 ∧
      (∀ j, (G.coeff j).IsHomogeneous (w * (q.natDegree-j))) ∧
      (G.map (evalZ (invGaps z))).eval (b * θ) = 0 := by
  let D := q.natDegree
  let ξ := invGaps z
  let v (j : ℕ) : ℝ := (q.coeff j : ℝ)
  have hv (j : ℕ) : HomogeneousValue ξ (v j) :=
    HomogeneousValue.of_mem hz (q.coeff j).property
  obtain ⟨w,B,A,hB,hb,hc⟩ := HomogeneousValue.simultaneous (Finset.range D) v hv
  let c (i : ℕ) := A i * B^(D-i-1)
  let G := monicFrom D c
  obtain ⟨hG,hdeg⟩ := monicFrom.spec D c
  refine ⟨G,w,B,hG,hdeg,hb,?_,?_⟩
  · intro j
    change (G.coeff j).IsHomogeneous (w * (D-j))
    unfold G
    rw [monicFrom.coeff]
    split
    · split
      · next hj =>
          rw [hj,Nat.sub_self,mul_zero]
          exact MvPolynomial.isHomogeneous_one _ _
      have hj : j < D := by omega
      rw [show w*(D-j) = w+w*(D-j-1) by
        calc _ = w*(1+(D-j-1)) := by congr 1; omega
             _ = _ := by ring]
      exact (hc j (Finset.mem_range.mpr hj)).1.mul (hB.pow _)
    exact MvPolynomial.isHomogeneous_zero _ _ _
  apply (eval_scaled_coefficients (p := G.map (evalZ ξ))
    (q := q.map (algebraMap (relativeField z) ℝ)) (D := D)
    ((hG.natDegree_map _).trans hdeg) (hq.natDegree_map _)
    (b := evalZ ξ B) (θ := θ) ?_).trans
  · rw [eval_map_algebraMap,he,mul_zero]
  intro j
  unfold G
  rw [coeff_map,coeff_map,monicFrom.coeff]
  split
  · split
    · next hj =>
        rw [hj,Nat.sub_self,pow_zero,one_mul,hq.coeff_natDegree]
        simp
    have hj : j < D := by omega
    unfold c
    rw [_root_.map_mul, _root_.map_pow, (hc j (Finset.mem_range.mpr hj)).2]
    change v j * _ * _ = _ * v j
    conv_rhs => rw [show D-j = (D-j-1)+1 by omega,pow_succ]
    ring
  next hj =>
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hj)]
    simp

theorem weighted_primitive {z : GapVector} (hz : z 7 ≠ 0)
    (hi : AlgebraicIndependent ℚ z) {θ : ℝ} (hθ : IsAlgebraic (relativeField z) θ) :
    ∃ (A : WeightedEquation (minpoly (relativeField z) θ).natDegree) (b : ℝ),
      b ∈ parameterField (invGaps z) ∧ b ≠ 0 ∧
        (A.P.map (evReal (invGaps z))).eval (b * θ) = 0 := by
  let q := minpoly (relativeField z) θ
  let D := q.natDegree
  let ξ := invGaps z
  have hq : q.Monic := minpoly.monic hθ.isIntegral
  have hD : 0 < D := minpoly.natDegree_pos hθ.isIntegral
  obtain ⟨G,w,B,hG,hdeg,hb,hw,he⟩ := integer_equation hz hq θ (minpoly.aeval _ _)
  let b := evalZ ξ B
  let incl : IntGapPolynomial →+* GapPolynomial := MvPolynomial.map (Int.castRingHom ℚ)
  let P := G.map incl
  have hp : P.Monic := hG.map incl
  have hd : P.natDegree = D := (hG.natDegree_map incl).trans hdeg
  have hroot : (P.map (evReal ξ)).eval (b*θ) = 0 := by
    unfold P incl
    rw [Polynomial.map_map,evReal_integral]
    exact he
  have hirr : Irreducible P := irreducible_scaled (evalZ_mem ξ B) hb P hp hroot
    (hd.trans (relative_minpoly_degree hi hθ)) (hd.symm ▸ hD).ne'
  let ev (p : LengthVector) := MvPolynomial.eval (fun i => (p i : ℤ))
  refine ⟨⟨hD,P,hp,hirr,hd,w,?_,fun p => G.map (ev p),fun p => hG.map _,?_⟩,
    b,evalZ_mem ξ B,hb,hroot⟩
  · intro j
    unfold P
    rw [coeff_map]
    exact (hw j).map _
  intro p
  change (G.map (ev p)).map _ = (G.map incl).map _
  rw [Polynomial.map_map,Polynomial.map_map]
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [ev,evalAt,incl]
  · intro i
    simp [ev,evalAt,incl]

end SynchronousBinary.Tsirelson.Word
