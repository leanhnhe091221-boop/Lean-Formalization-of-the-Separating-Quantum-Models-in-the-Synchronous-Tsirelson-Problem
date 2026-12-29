import SynchronousBinary.Tsirelson.ArithmeticResultant

/-! Generic-degree and coprimality exclusions on the direction of the
specialization line. This also clears all rational coefficients, retaining
the exact rational function and the degree bound. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Polynomial

variable {J : Type*}

theorem restrict_coprime (P Q : RationalParameters J) (hp : IsRelPrime P Q)
    (a : Parameters J) (ha : evalAt a P ≠ 0) (hb : evalAt a Q ≠ 0) :
    ∃ E : RationalParameters J, E ≠ 0 ∧ ∀ d : Parameters J, evalAt d E ≠ 0 →
      IsCoprime (restrictTo a d P) (restrictTo a d Q) ∧
      P.totalDegree ≤ (restrictTo a d P).natDegree ∧
      Q.totalDegree ≤ (restrictTo a d Q).natDegree := by
  let f := genericLine a P
  let g := genericLine a Q
  have hf : f ≠ 0 := by
    intro hz
    have hh := generic_origin a P
    rw [show genericLine a P = 0 from hz,Polynomial.map_zero] at hh
    exact ha (C_eq_zero.mp hh.symm)
  have hg : g ≠ 0 := by
    intro hz
    have hh := generic_origin a Q
    rw [show genericLine a Q = 0 from hz,Polynomial.map_zero] at hh
    exact hb (C_eq_zero.mp hh.symm)
  have hr := resultant_ne_zero_of_relprime hf (generic_relprime hp a ha)
  refine ⟨f.leadingCoeff * g.leadingCoeff * f.resultant g,
    mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hf) (leadingCoeff_ne_zero.mpr hg)) hr,?_⟩
  intro d hd
  rw [_root_.map_mul,_root_.map_mul] at hd
  obtain ⟨hm,hr'⟩ := mul_ne_zero_iff.mp hd
  obtain ⟨hf',hg'⟩ := mul_ne_zero_iff.mp hm
  have hfd := natDegree_map_of_leadingCoeff_ne_zero (evalAt d) hf'
  have hgd := natDegree_map_of_leadingCoeff_ne_zero (evalAt d) hg'
  rw [← generic_specialize,← generic_specialize]
  have hne : (f.map (evalAt d)).resultant (g.map (evalAt d)) ≠ 0 := by
    rw [hfd,hgd,resultant_map_map]
    exact hr'
  refine ⟨?_, (generic_degree a P).trans_eq hfd.symm,(generic_degree a Q).trans_eq hgd.symm⟩
  by_contra h
  apply hne
  apply resultant_eq_zero_iff.mpr
  refine ⟨.inl ?_, h⟩
  intro hz
  have h := congrArg (fun p => Polynomial.coeff p f.natDegree) hz
  simp only [coeff_map,coeff_natDegree,coeff_zero] at h
  exact hf' h

private theorem clear_one (p : ℚ[X]) :
    ∃ (a : ℤ) (P : ℤ[X]), a ≠ 0 ∧ P.map (Int.castRingHom ℚ) = C (a : ℚ) * p := by
  obtain ⟨a,ha,h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  refine ⟨a,IsLocalization.integerNormalization (nonZeroDivisors ℤ) p,nonZeroDivisors.ne_zero ha,?_⟩
  rw [← smul_eq_C_mul,Int.cast_smul_eq_zsmul]
  exact h

theorem rational_line_of_coprime (p q : ℚ[X]) (hpq : IsCoprime p q) (hd : 2 ≤ q.natDegree) :
    ∃ r : RationalLine, ∀ n : ℕ, r.value n =
      ((p.eval (n : ℚ) : ℚ) : ℝ) / ((q.eval (n : ℚ) : ℚ) : ℝ) := by
  obtain ⟨a,P,ha,hP⟩ := clear_one p
  obtain ⟨b,Q,hb,hQ⟩ := clear_one q
  let k : ℚ := a * (b : ℚ)
  have hk : k ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr ha) (Int.cast_ne_zero.mpr hb)
  have h1 : (C b * P).map (Int.castRingHom ℚ) = C k * p := by
    rw [Polynomial.map_mul,map_C,hP,← mul_assoc,← _root_.map_mul,mul_comm _ (a : ℚ)]
    rfl
  have h2 : (C a * Q).map (Int.castRingHom ℚ) = C k * q := by
    rw [Polynomial.map_mul,map_C,hQ,← mul_assoc,← _root_.map_mul]
    rfl
  have hu : IsUnit (C k) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hk)
  have hcop : IsCoprime ((C b * P).map (Int.castRingHom ℚ)) ((C a * Q).map (Int.castRingHom ℚ)) := by
    rwa [h1,h2,isCoprime_mul_unit_left_left hu,isCoprime_mul_unit_left_right hu]
  have hdeg : 2 ≤ (C a * Q).natDegree := by
    have hi : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
    rw [← natDegree_map_eq_of_injective hi,h2,natDegree_C_mul hk]
    exact hd
  refine ⟨⟨_,_,hcop,hdeg⟩,?_⟩
  intro n
  have hev (A : ℤ[X]) (B : ℚ[X]) (h : A.map (Int.castRingHom ℚ) = C k * B) :
      ((A.eval (n : ℤ) : ℤ) : ℝ) = (k : ℝ) * ((B.eval (n : ℚ) : ℚ) : ℝ) := by
    have he := eval_map_apply (p := A) (Int.castRingHom ℚ) (n : ℤ)
    rw [h,eval_mul,eval_C] at he
    simpa only [Int.coe_castRingHom,Int.cast_natCast,Rat.cast_mul,Rat.cast_intCast]
      using congrArg (fun x : ℚ => (x : ℝ)) he.symm
  simp only [RationalLine.value,hev _ _ h1,hev _ _ h2]
  exact mul_div_mul_left _ _ (Rat.cast_ne_zero.mpr hk)

private theorem clear_coefficients (E : RationalParameters J) :
    ∃ (a : ℤ) (P : MvPolynomial J ℤ), a ≠ 0 ∧
      MvPolynomial.map (Int.castRingHom ℚ) P = MvPolynomial.C (a : ℚ) * E := by
  induction E using MvPolynomial.induction_on with
  | C x =>
    refine ⟨x.den,MvPolynomial.C x.num,by exact_mod_cast x.den_ne_zero,?_⟩
    rw [MvPolynomial.map_C,← _root_.map_mul,Int.coe_castRingHom,Int.cast_natCast]
    have hx : (x.num : ℚ) / x.den = x := Rat.num_div_den x
    rw [mul_comm,← div_eq_iff (by exact_mod_cast x.den_ne_zero : (x.den : ℚ) ≠ 0) |>.mp hx]
  | add p q hp hq =>
    obtain ⟨a,P,ha,hP⟩ := hp
    obtain ⟨b,Q,hb,hQ⟩ := hq
    refine ⟨a*b,MvPolynomial.C b * P + MvPolynomial.C a * Q,mul_ne_zero ha hb,?_⟩
    rw [_root_.map_add,_root_.map_mul,_root_.map_mul,MvPolynomial.map_C,MvPolynomial.map_C,
      Int.coe_castRingHom,Int.cast_mul,_root_.map_mul,hP,hQ]
    ring
  | mul_X p j hp =>
    obtain ⟨a,P,ha,hP⟩ := hp
    exact ⟨a,P * MvPolynomial.X j,ha,by rw [_root_.map_mul,hP,MvPolynomial.map_X,mul_assoc]⟩

theorem direction_exclusion (E : RationalParameters J) (hE : E ≠ 0) :
    ∃ P : MvPolynomial J ℤ, P ≠ 0 ∧ ∀ d : Parameters J,
      MvPolynomial.eval (fun i => (d i : ℤ)) P ≠ 0 → evalAt d E ≠ 0 := by
  obtain ⟨a,P,ha,hP⟩ := clear_coefficients E
  have ha' : (MvPolynomial.C (a : ℚ) : RationalParameters J) ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.C_injective J ℚ)).mpr (Int.cast_ne_zero.mpr ha)
  refine ⟨P,?_,?_⟩
  · intro hz
    rw [hz,_root_.map_zero] at hP
    exact (mul_ne_zero ha' hE) hP.symm
  intro d hd h
  have ht := MvPolynomial.map_eval (Int.castRingHom ℚ) (fun i => (d i : ℤ)) P
  rw [hP,_root_.map_mul] at ht
  simp only [Function.comp_def,Int.coe_castRingHom,Int.cast_natCast] at ht
  unfold evalAt at h
  rw [h,mul_zero] at ht
  exact hd (Int.cast_eq_zero.mp ht)

/-- A reduced function in the reciprocal-gap coordinates as in Appendix A.2. -/
structure GapFraction (J : Type*) where
  numerator : RationalParameters J
  denominator : RationalParameters J
  nonzero : numerator ≠ 0
  coprime : IsRelPrime numerator denominator
  degree : 2 ≤ denominator.totalDegree

namespace GapFraction

def value (F : GapFraction J) (b : Parameters J) : ℝ :=
  (evalAt b F.numerator : ℝ) / (evalAt b F.denominator : ℝ)

/-- The base-point and direction conditions are polynomial exclusions. -/
theorem line (F : GapFraction J) :
    ∃ E : RationalParameters J, E ≠ 0 ∧ ∀ a : Parameters J, evalAt a E ≠ 0 →
      ∃ P : MvPolynomial J ℤ, P ≠ 0 ∧ ∀ d : Parameters J,
        MvPolynomial.eval (fun i => (d i : ℤ)) P ≠ 0 →
        ∃ r : RationalLine, ∀ n : ℕ, F.value (affinePoint a d n) = r.value n := by
  have hd : F.denominator ≠ 0 := by
    intro hz
    have h := F.degree
    simp [hz] at h
  refine ⟨F.numerator * F.denominator,mul_ne_zero F.nonzero hd,?_⟩
  intro a ha
  rw [_root_.map_mul] at ha
  obtain ⟨ha₁,ha₂⟩ := mul_ne_zero_iff.mp ha
  obtain ⟨E,hE,he⟩ := restrict_coprime _ _ F.coprime a ha₁ ha₂
  obtain ⟨P,hP,hp⟩ := direction_exclusion E hE
  refine ⟨P,hP,?_⟩
  intro d hd'
  obtain ⟨hcop,_,hdeg⟩ := he d (hp d hd')
  obtain ⟨r,hr⟩ := rational_line_of_coprime _ _ hcop (F.degree.trans hdeg)
  exact ⟨r,fun n => by rw [hr,eval_restrict,eval_restrict]; rfl⟩

end GapFraction
end SynchronousBinary.Tsirelson.Word
