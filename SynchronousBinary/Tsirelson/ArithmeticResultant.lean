import SynchronousBinary.Tsirelson.ArithmeticFamily
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.MvPolynomial.Basic

/-! A generic affine line preserves relatively prime polynomials. The
resultant is taken over the polynomial ring of directions. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Polynomial

theorem resultant_ne_zero_of_relprime {R : Type*} [CommRing R] [IsDomain R]
    [DecompositionMonoid R[X]] {f g : R[X]} (hf : f ≠ 0)
    (h : IsRelPrime f g) : f.resultant g ≠ 0 := by
  classical
  let B := ((degreeLT.basis R f.natDegree).prod
    (degreeLT.basis R g.natDegree)).reindex finSumFinEquiv
  let C' := degreeLT.basis R (f.natDegree + g.natDegree)
  let T := sylvesterMap f g le_rfl le_rfl
  intro hz
  change (sylvester f g f.natDegree g.natDegree).det = 0 at hz
  rw [← toMatrix_sylvesterMap' f g le_rfl le_rfl] at hz
  obtain ⟨v,hv,hz'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  obtain ⟨x,rfl⟩ := B.equivFun.surjective v
  have hzero : T x = 0 := by
    apply C'.equivFun.injective
    rw [_root_.map_zero,Module.Basis.equivFun_apply,← LinearMap.toMatrix_mulVec_repr B]
    exact hz'
  have hfg : f * (x.2 : R[X]) + g * (x.1 : R[X]) = 0 := by
    rw [← sylvesterMap_apply_coe f g le_rfl le_rfl x]
    exact congrArg Subtype.val hzero
  have hdiv : f ∣ g * (x.1 : R[X]) := by
    rw [eq_neg_of_add_eq_zero_right hfg]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  have h1 : (x.1 : R[X]) = 0 := by
    by_contra hx
    have ht := degree_le_of_dvd (h.dvd_of_dvd_mul_left hdiv) hx
    rw [degree_eq_natDegree hf] at ht
    exact (mem_degreeLT.mp x.1.property).not_ge ht
  rw [h1,mul_zero,add_zero] at hfg
  have h2 := (mul_eq_zero.mp hfg).resolve_left hf
  have hx : x = 0 := Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  exact hv (by rw [hx,_root_.map_zero])

variable {J : Type*}

def genericLine (a : Parameters J) :
    RationalParameters J →+* Polynomial (RationalParameters J) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun j => C (MvPolynomial.C (a j : ℚ)) + X * C (MvPolynomial.X j))

theorem generic_specialize (a d : Parameters J) (P : RationalParameters J) :
    (genericLine a P).map (evalAt d) = restrictTo a d P := by
  have h : (mapRingHom (evalAt d)).comp (genericLine a) = restrictTo a d := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [evalAt,genericLine,restrictTo]
    · intro i
      simp [evalAt,genericLine,restrictTo]; exact mul_comm _ _
  exact DFunLike.congr_fun h P

theorem generic_origin (a : Parameters J) (P : RationalParameters J) :
    (genericLine a P).map MvPolynomial.constantCoeff = C (evalAt a P) := by
  have h : (mapRingHom MvPolynomial.constantCoeff).comp (genericLine a) = C.comp (evalAt a) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [evalAt,genericLine]
    · intro i
      simp [evalAt,genericLine]
  exact DFunLike.congr_fun h P

private def shift (a : Parameters J) (t : ℚ) : RationalParameters J →+* RationalParameters J :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun j => MvPolynomial.C (a j : ℚ) + MvPolynomial.C t * MvPolynomial.X j)

private def unshift (a : Parameters J) (t : ℚ) : RationalParameters J →+* RationalParameters J :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun j => MvPolynomial.C t⁻¹ * (MvPolynomial.X j - MvPolynomial.C (a j : ℚ)))

private theorem shift_inverse (a : Parameters J) (t : ℚ) (ht : t ≠ 0) :
    (shift a t).comp (unshift a t) = RingHom.id _ ∧
      (unshift a t).comp (shift a t) = RingHom.id _ := by
  constructor
  · apply MvPolynomial.ringHom_ext
    · intro r
      simp [shift,unshift]
    intro j
    simp [shift,unshift]
    rw [← mul_assoc,← _root_.map_mul,inv_mul_cancel₀ ht,_root_.map_one,one_mul]
  · apply MvPolynomial.ringHom_ext
    · intro r
      simp [shift,unshift]
    intro j
    simp [shift,unshift]
    rw [← mul_assoc,← _root_.map_mul,mul_inv_cancel₀ ht,_root_.map_one,one_mul]
    ring

private theorem generic_eval (a : Parameters J) (t : ℚ) (P : RationalParameters J) :
    (genericLine a P).eval (MvPolynomial.C t) = shift a t P := by
  have h : (evalRingHom (MvPolynomial.C t)).comp (genericLine a) = shift a t := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [genericLine,shift]
    · intro i
      simp [genericLine,shift]; exact mul_comm _ _
  exact DFunLike.congr_fun h P

private theorem shift_relprime (a : Parameters J) (t : ℚ) (ht : t ≠ 0)
    {P Q : RationalParameters J} (hp : IsRelPrime P Q) :
    IsRelPrime (shift a t P) (shift a t Q) := by
  intro r h₁ h₂
  obtain ⟨h,h'⟩ := shift_inverse a t ht
  have hφ (x : RationalParameters J) : unshift a t (shift a t x) = x := DFunLike.congr_fun h' x
  have hψ (x : RationalParameters J) : shift a t (unshift a t x) = x := DFunLike.congr_fun h x
  have hr : IsUnit (unshift a t r) := hp
    (by simpa only [hφ] using _root_.map_dvd (unshift a t) h₁)
    (by simpa only [hφ] using _root_.map_dvd (unshift a t) h₂)
  simpa only [hψ] using hr.map (shift a t)

/-- A common divisor on the universal line has no dependence on any
direction variable, because each nonzero parameter gives an automorphism. -/
private theorem common_constant {P Q : RationalParameters J} (hp : IsRelPrime P Q)
    (a : Parameters J) {D : Polynomial (RationalParameters J)}
    (h₁ : D ∣ genericLine a P) (h₂ : D ∣ genericLine a Q) :
    D = (D.map MvPolynomial.constantCoeff).map MvPolynomial.C := by
  let f := fun n : ℕ => (MvPolynomial.C ((n+1 : ℕ) : ℚ) : RationalParameters J)
  have hf : Function.Injective f := by
    intro i j h
    apply Nat.succ.inj
    exact Nat.cast_injective (MvPolynomial.C_injective J ℚ h)
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective hf).mono
  rintro _ ⟨n,rfl⟩
  let t := ((n+1 : ℕ) : ℚ)
  have ht : t ≠ 0 := by unfold t; positivity
  have h : IsUnit (D.eval (MvPolynomial.C t)) := shift_relprime a t ht hp
    (by rw [← generic_eval]; exact eval_dvd h₁) (by rw [← generic_eval]; exact eval_dvd h₂)
  obtain ⟨c,_,hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp h
  change D.eval (MvPolynomial.C t) = ((D.map MvPolynomial.constantCoeff).map MvPolynomial.C).eval
    (MvPolynomial.C t)
  have hev := eval_map_apply (p := D) MvPolynomial.constantCoeff (MvPolynomial.C t)
  rw [MvPolynomial.constantCoeff_C,hc,MvPolynomial.constantCoeff_C] at hev
  rw [eval_map_apply,hev,hc]

theorem generic_relprime {P Q : RationalParameters J} (hp : IsRelPrime P Q)
    (a : Parameters J) (ha : evalAt a P ≠ 0) : IsRelPrime (genericLine a P) (genericLine a Q) := by
  intro D h₁ h₂
  have hd := Polynomial.map_dvd MvPolynomial.constantCoeff h₁
  rw [generic_origin] at hd
  have h : IsUnit (D.map MvPolynomial.constantCoeff) :=
    isUnit_of_dvd_unit hd (isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha))
  rw [common_constant hp a h₁ h₂]
  exact h.map (mapRingHom MvPolynomial.C)


private theorem unshift_X (a : Parameters J) (j : J) :
    (unshift a 1 (MvPolynomial.X j)).totalDegree ≤ 1 := by
  have h : unshift a 1 (MvPolynomial.X j) =
      MvPolynomial.X j + MvPolynomial.C (-(a j : ℚ)) := by simp [unshift,sub_eq_add_neg]
  rw [h]
  exact (MvPolynomial.totalDegree_add _ _).trans (by rw [MvPolynomial.totalDegree_X,MvPolynomial.totalDegree_C]; decide)

private theorem unshift_C (a : Parameters J) (c : ℚ) :
    (unshift a 1 (MvPolynomial.C c)).totalDegree = 0 := by simp [unshift]

private theorem unshift_coeff (a : Parameters J) (P : RationalParameters J) (i : ℕ) :
    (unshift a 1 ((genericLine a P).coeff i)).totalDegree ≤ i := by
  induction P using MvPolynomial.induction_on generalizing i with
  | C c =>
    have h : genericLine a (MvPolynomial.C c) = C (MvPolynomial.C c) := by simp [genericLine]
    rw [h,coeff_C]
    split
    · rw [unshift_C]; omega
    · simp
  | add p q hp hq =>
    rw [_root_.map_add,coeff_add,_root_.map_add]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hp i) (hq i))
  | mul_X p j hp =>
    have h : genericLine a (MvPolynomial.X j) =
        C (MvPolynomial.C (a j : ℚ)) + X * C (MvPolynomial.X j) := by simp [genericLine]
    rw [_root_.map_mul,h,mul_add,← mul_assoc,coeff_add,coeff_mul_C,coeff_mul_C,
      _root_.map_add,_root_.map_mul,_root_.map_mul]
    apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le
    · apply (MvPolynomial.totalDegree_mul _ _).trans
      rw [unshift_C,add_zero]
      exact hp i
    cases i with
    | zero => simp
    | succ i =>
      rw [coeff_mul_X]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hp i) (unshift_X _ _))

/-- The generic line retains at least the original total degree. -/
theorem generic_degree (a : Parameters J) (P : RationalParameters J) :
    P.totalDegree ≤ (genericLine a P).natDegree := by
  have he : unshift a 1 ((genericLine a P).eval 1) = P := by
    have h := generic_eval a 1 P
    rw [_root_.map_one] at h
    rw [h]
    exact DFunLike.congr_fun (shift_inverse a 1 one_ne_zero).2 P
  have he' := congrArg (fun q => unshift a 1 (q.eval 1))
    (genericLine a P).as_sum_range_C_mul_X_pow
  change unshift a 1 ((genericLine a P).eval 1) = _ at he'
  rw [he] at he'
  simp only [eval_finsetSum,eval_mul,eval_pow,eval_X,one_pow,eval_C,mul_one,
    _root_.map_sum] at he'
  nth_rw 1 [he']
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  exact (unshift_coeff a P i).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

end SynchronousBinary.Tsirelson.Word
