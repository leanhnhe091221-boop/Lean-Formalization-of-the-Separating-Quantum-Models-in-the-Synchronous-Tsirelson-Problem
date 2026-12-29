import SynchronousBinary.Tsirelson.SplitDiagonal
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-! Exact Pauli coordinates for an anticommuting pair of symmetries. Conjugation
of the double amplification avoids choosing any basis or identifying a corner. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Split
open Matrix
set_option maxHeartbeats 1200000

variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

private def amplify : A →⋆ₐ[ℂ] Half A where
  toAlgHom := Matrix.scalarAlgHom (Fin 2) ℂ
  map_star' z := by
    simp [Matrix.scalar_apply,Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose]

omit [StarModule ℂ A] in
private theorem amplify_apply (z : A) :
    amplify z = diagonal fun _ => z := rfl

private theorem pauli_intertwiner (U V : A) (hu : IsSelfAdjoint U) (hv : IsSelfAdjoint V)
    (hu2 : U*U = 1) (hv2 : V*V = 1) (hanti : U*V = -(V*U)) :
    ∃ W : Half A, star W = W ∧ W*W = 1 ∧
      W * amplify U = carrier 1 1 0 * W ∧ W * amplify V = carrier 1 0 1 * W := by
  let p := (1/2:ℂ) • (1+U)
  let q := 1-p
  have hp : star p = p := by simp [p,star_smul,hu.star_eq]
  have hq : star q = q := by simp [q,hp]
  have hpU : p*U = p := by simp only [p,smul_mul_assoc,add_mul,one_mul,hu2]; module
  have hqU : q*U = -q := by
    rw [show q = 1-p from rfl,sub_mul,one_mul,hpU]
    unfold p
    module
  have hVp : V*p = q*V := by
    simp only [q,p,smul_mul_assoc,mul_smul_comm,sub_mul,mul_add,add_mul,one_mul,mul_one,hanti]
    module
  have hp2 : p*p = p := by
    calc
      _ = p*((1/2:ℂ) • (1+U)) := rfl
      _ = p := by rw [mul_smul_comm,mul_add,mul_one,hpU]; module
  have hpq : p*q = 0 := by rw [show q = 1-p from rfl,mul_sub,mul_one,hp2,sub_self]
  have hqp : q*p = 0 := by rw [show q = 1-p from rfl,sub_mul,one_mul,hp2,sub_self]
  have hq2 : q*q = q := by
    calc
      _ = (1-p)*q := rfl
      _ = q := by rw [sub_mul,one_mul,hpq,sub_zero]
  have hsum : p+q = 1 := by unfold q; abel
  have hVpV : V*p*V = q := by rw [hVp,mul_assoc,hv2,mul_one]
  have hpVp : p*V*p = 0 := by rw [mul_assoc,hVp,← mul_assoc,hpq,zero_mul]
  have hVU : V*U = -(U*V) := by rw [hanti,neg_neg]
  let W : Half A := !![p,V*p;p*V,q]
  refine ⟨W,?_,?_,?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [W,Matrix.star_apply,hp,hq,hv.star_eq]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W,mul_apply,Fin.sum_univ_two,one_apply,hp2,hq2]
    · rw [← mul_assoc,mul_assoc V p p,hp2,hVpV,hsum]
    · rw [← mul_assoc,hpVp,mul_assoc,hpq,mul_zero,add_zero]
    · rw [hpVp,← mul_assoc,hqp,zero_mul,add_zero]
    · rw [← mul_assoc,mul_assoc p V V,hv2,mul_one,hp2,hsum]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W,carrier,rotateDiag,amplify_apply,mul_apply,
        Fin.sum_univ_two,diagonal_apply,hpU,hqU]
    · rw [mul_assoc,hpU]
    · rw [mul_assoc,hVU,mul_neg,← mul_assoc,hpU]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W,carrier,rotateDiag,amplify_apply,mul_apply,
        Fin.sum_univ_two,diagonal_apply,hVpV,hVp.symm]
    rw [mul_assoc,hv2,mul_one]

/-- A single trace-preserving unital star homomorphism puts both symmetries
in the standard Pauli frame, without a finite-dimensionality assumption. -/
theorem pauli_embedding (τ : A →ₗ[ℂ] ℂ) (htr : ∀ a b, τ (a*b) = τ (b*a))
    (U V : A) (hu : IsSelfAdjoint U) (hv : IsSelfAdjoint V)
    (hu2 : U*U = 1) (hv2 : V*V = 1) (hanti : U*V = -(V*U)) :
    ∃ φ : A →⋆ₐ[ℂ] Half A, (∀ z, halfTrace τ (φ z) = τ z) ∧
      φ U = carrier 1 1 0 ∧ φ V = carrier 1 0 1 := by
  obtain ⟨W,hw,hw2,hu',hv'⟩ := pauli_intertwiner U V hu hv hu2 hv2 hanti
  let w : unitary (Half A) := ⟨W,by
    change star W * W = 1 ∧ W * star W = 1
    rw [hw]
    exact ⟨hw2,hw2⟩⟩
  let φ := (Unitary.conjStarAlgAut ℂ (Half A) w).toStarAlgHom.comp amplify
  have he (z : A) : φ z = W * amplify z * W := by
    change W * amplify z * star W = _
    rw [hw]
  refine ⟨φ,?_,?_,?_⟩
  · intro z
    rw [he,half_cyclic τ htr _ W,← mul_assoc,hw2,one_mul]
    simp [halfTrace,amplify_apply]
  · rw [he,hu',mul_assoc,hw2,mul_one]
  · rw [he,hv',mul_assoc,hw2,mul_one]

omit [StarModule ℂ A] in
theorem map_carrier (φ : A →⋆ₐ[ℂ] Half A) {U V : A}
    (hu : φ U = carrier 1 1 0) (hv : φ V = carrier 1 0 1) (x y : ℝ) :
    φ ((x:ℂ) • U + (y:ℂ) • V) = carrier 1 x y := by
  rw [map_add,map_smul,map_smul,hu,hv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [carrier,rotateDiag]

omit [StarRing A] [StarModule ℂ A] in
private theorem carrier_comm_entries {x y : ℝ} (hn : x^2+y^2=1)
    (D : Half A) (hc : D * carrier 1 x y = carrier 1 x y * D) :
    D 0 1 = D 1 0 ∧ (y:ℂ) • dif (D 0 0) (D 1 1) = (x:ℂ) • D 0 1 := by
  have h00 := congrFun (congrFun hc 0) 0
  have h01 := congrFun (congrFun hc 0) 1
  have h10 := congrFun (congrFun hc 1) 0
  simp [carrier,rotateDiag,mul_apply,Fin.sum_univ_two]
    at h00 h01 h10
  have aux (w : A) (h : (y:ℂ) • D 0 0 + -((x:ℂ) • w) =
      (x:ℂ) • w + (y:ℂ) • D 1 1) :
      (y:ℂ) • dif (D 0 0) (D 1 1) = (x:ℂ) • w := by
    calc
      _ = (1/2:ℂ) • (((y:ℂ) • D 0 0 + -((x:ℂ) • w)) +
          (x:ℂ) • w - (y:ℂ) • D 1 1) := by unfold dif; module
      _ = _ := by rw [h]; module
  have hz := aux (D 0 1) h01
  refine ⟨?_,hz⟩
  by_cases hy : y = 0
  · have hx : x ≠ 0 := by intro h; simp [h,hy] at hn
    apply smul_right_injective A (Complex.ofReal_ne_zero.mpr hx)
    exact hz.symm.trans (aux (D 1 0) h10.symm)
  · exact smul_right_injective A (Complex.ofReal_ne_zero.mpr hy) h00

omit [StarRing A] [StarModule ℂ A] in
private theorem rotated_power_branches (τ : A →ₗ[ℂ] ℂ)
    {x y : ℝ} (hn : x^2+y^2=1) (p q : A) (k : ℕ) :
    τ (p^k) = halfTrace τ ((1 + carrier 1 x y) * rotated x y p q ^ k) ∧
    τ (q^k) = halfTrace τ ((1 - carrier 1 x y) * rotated x y p q ^ k) := by
  have hp : 1 + carrier 1 x y = rotateDiag x y (1:A) 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [carrier,rotateDiag,one_apply,sub_eq_add_neg]
  have hm : 1 - carrier 1 x y = rotateDiag x y (1:A) (-1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [carrier,rotateDiag,one_apply,sub_eq_add_neg]
  rw [hp,hm,rotated_pow hn,rotated,rotateDiag_mul hn,rotateDiag_mul hn]
  constructor <;> simp [halfTrace,rotateDiag,mid,dif] <;> ring

/-- Each element commuting with the Pauli direction has two diagonal
components. Their full power moments come from the two weighted traces. -/
theorem extract_rotated (τ : A →ₗ[ℂ] ℂ) (_htr : ∀ a b, τ (a*b)=τ (b*a))
    {x y : ℝ} (hn : x^2+y^2=1) (D : Half A) (hD : IsSelfAdjoint D)
    (hc : D * carrier 1 x y = carrier 1 x y * D) :
    ∃ p q : A, IsSelfAdjoint p ∧ IsSelfAdjoint q ∧ D = rotated x y p q ∧
      ∀ k : ℕ, τ (p^k) = halfTrace τ ((1 + carrier 1 x y) * D ^ k) ∧
        τ (q^k) = halfTrace τ ((1 - carrier 1 x y) * D ^ k) := by
  obtain ⟨hw,hz⟩ := carrier_comm_entries hn D hc
  have he (i j) : star (D i j) = D j i :=
    congrFun (congrFun (show Dᴴ = D from hD) j) i
  let b := mid (D 0 0) (D 1 1)
  let z := dif (D 0 0) (D 1 1)
  let c := (x:ℂ) • z + (y:ℂ) • D 0 1
  have hb : IsSelfAdjoint b := by
    change star b = b
    simp [b,mid,star_smul,he]
  have hc' : IsSelfAdjoint c := by
    change star c = c
    simp [c,z,dif,star_smul,he,hw]
  have h : (x:ℂ)^2 + (y:ℂ)^2 = 1 := by exact_mod_cast hn
  have h1 : (x:ℂ) • c = z := by
    calc
      _ = (x:ℂ)^2 • z + (y:ℂ) • ((x:ℂ) • D 0 1) := by unfold c; module
      _ = ((x:ℂ)^2 + (y:ℂ)^2) • z := by rw [← hz]; unfold z; module
      _ = z := by rw [h,one_smul]
  have h2 : (y:ℂ) • c = D 0 1 := by
    calc
      _ = (x:ℂ) • ((y:ℂ) • z) + (y:ℂ)^2 • D 0 1 := by unfold c; module
      _ = ((x:ℂ)^2 + (y:ℂ)^2) • D 0 1 := by unfold z; rw [hz]; module
      _ = D 0 1 := by rw [h,one_smul]
  have hd : D = rotated x y (b+c) (b-c) := by
    have hm : mid (b+c) (b-c) = b := by unfold mid; module
    have hd : dif (b+c) (b-c) = c := by unfold dif; module
    rw [rotated,hm,hd]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotateDiag,h1,h2]
    · exact (mid_add_dif _ _).symm
    · exact hw.symm
    · exact (mid_sub_dif _ _).symm
  refine ⟨b+c,b-c,hb.add hc',hb.sub hc',hd,fun k => ?_⟩
  rw [hd]
  exact rotated_power_branches τ hn _ _ k

end SynchronousBinary.Tsirelson.Split
