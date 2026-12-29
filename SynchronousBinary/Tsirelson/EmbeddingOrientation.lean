import SynchronousBinary.Tsirelson.EmbeddingOrientationConj
import SynchronousBinary.Tsirelson.EmbeddingOrientationSplit

/-! §17. Resolving the scalar orientation in a doubled matrix limit.
The support is the direct sum of the positive sector with the entrywise
conjugate of the negative sector. Its trace is 1/6. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000

namespace SynchronousBinary.Tsirelson
open Filter MatrixAnalysis Corners SpectralTest
open scoped Topology ComplexConjugate

namespace Orientation
variable {d : ℕ → ℕ} {F : Ultrafilter ℕ} {Γ : Type*} [Monoid Γ]

def double (x y : MQ d F) : Amplify.Block 2 (MQ d F) :=
  Matrix.diagonal ![x,cj d F y]

theorem double_mul (x y v w : MQ d F) :
    double (x*v) (y*w) = double x y * double v w := by
  unfold double
  rw [Matrix.diagonal_mul_diagonal,cj_mul]
  apply congrArg Matrix.diagonal
  funext i
  fin_cases i <;> rfl

theorem double_star (x y : MQ d F) : double (star x) (star y) = star (double x y) := by
  unfold double
  rw [Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,cj_star]
  apply congrArg Matrix.diagonal
  funext i
  fin_cases i <;> rfl

theorem double_sector {P Q : MQ d F} {X Y : Γ → MQ d F} (hx : Sector P X) (hy : Sector Q Y) :
    Sector (double P Q) (fun u => double (X u) (Y u)) := by
  obtain ⟨hp,hx1,hax,hmx⟩ := hx
  obtain ⟨hq,hy1,hay,hmy⟩ := hy
  refine ⟨⟨?_,?_⟩,by dsimp only; rw [hx1,hy1],?_,?_⟩
  · change double P Q * double P Q = _
    rw [←double_mul,hp.isIdempotentElem.eq,hq.isIdempotentElem.eq]
  · change star (double P Q) = _
    rw [←double_star,hp.isSelfAdjoint.star_eq,hq.isSelfAdjoint.star_eq]
  · intro u
    constructor
    · rw [←double_mul,(hax u).left,(hay u).left]
    · rw [←double_mul,(hax u).right,(hay u).right]
    · rw [←double_star,←double_mul,(hax u).range,(hay u).range]
    · rw [←double_star,←double_mul,(hax u).initial,(hay u).initial]
  · intro u v
    dsimp only
    rw [hmx,hmy,double_mul]

theorem map_sector {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] (f : A →⋆ₐ[ℂ] B)
    {P : A} {X : Γ → A} (hx : Sector P X) : Sector (f P) (fun u => f (X u)) := by
  obtain ⟨hp,hx1,hax,hmx⟩ := hx
  refine ⟨hp.map f,by dsimp only; rw [hx1],?_,fun u v => by dsimp only; rw [hmx,map_mul]⟩
  intro u
  constructor
  · rw [←map_mul,(hax u).left]
  · rw [←map_mul,(hax u).right]
  · rw [←map_star,←map_mul,(hax u).range]
  · rw [←map_star,←map_mul,(hax u).initial]

theorem minus_identity (hd : ∀ n, 0 < d n) {P x : MQ d F} (hp : IsStarProjection P)
    (hx : Arrow P P x) (ht : (matrixUltratrace d hd F x).re = -(matrixUltratrace d hd F P).re) :
    x = -P := by
  apply eq_neg_of_add_eq_zero_left
  apply (matrixUltratrace_faithful d hd F _).mp
  apply Complex.ext _ (matrixUltratrace_gram_im d hd F _)
  rw [star_add,hp.isSelfAdjoint.star_eq,add_mul,mul_add,mul_add,hx.initial,
    hx.adjoint.right,hx.left,hp.isIdempotentElem.eq]
  simp only [matrixUltratrace_add,matrixUltratrace_star,Complex.add_re,Complex.star_def,
    Complex.conj_re,Complex.zero_re]
  linarith

theorem double_trace (hd : ∀ n, 0 < d n) (x y : MQ d F) :
    (∑ i, matrixUltratrace d hd F (double x y i i)) / (2:ℂ) =
      (matrixUltratrace d hd F x + star (matrixUltratrace d hd F y)) / 2 := by
  simp [Fin.sum_univ_two,double,cj_trace]

theorem trace_identity (a b t : ℂ) (ha : 3 * a.re = t.re) (hb : 3 * b.re = -t.im) :
    6 * (((1/2 : ℂ)*(a+(-Complex.I)*b) + star ((1/2 : ℂ)*(a+ -((-Complex.I)*b)))) / 2) = t := by
  apply Complex.ext <;>
    norm_num [Complex.star_def,Complex.mul_re,Complex.mul_im] <;> linarith


/-- Lift the real-part representation to an exact complex trace
representation. The new trace factor is 6 because the former support
had trace 1/3 and the new block amplification doubles the dimension. -/
theorem lift_complex (hd : ∀ n, 0 < d n) {P : MQ d F} {U : Γ → MQ d F}
    (h : Sector P U) (ht : matrixUltratrace d hd F P = 1/3)
    (z : Γ) (hz : ∀ u, z*u=u*z) (t : Γ → ℂ) (h1 : t 1=1)
    (hzt : ∀ u, t (z*u) = Complex.I * t u)
    (hr : ∀ u, 3 * (matrixUltratrace d hd F (U u)).re = (t u).re) :
    ∃ (Q : MQ (fun i => 2*d i) F) (V : Γ → MQ (fun i => 2*d i) F),
      Sector Q V ∧ ∀ u, 6 * matrixUltratrace (fun i => 2*d i)
        (fun i => Nat.mul_pos (by decide : 0 < 2) (hd i)) F (V u) = t u := by
  have hzz : U (z*z) = -P := by
    apply minus_identity hd h.1 (h.2.2.1 (z*z))
    have hi := hzt 1
    rw [mul_one,h1,mul_one] at hi
    have he := hr (z*z)
    rw [hzt,hi,Complex.I_mul_I] at he
    rw [ht]
    norm_num at he ⊢
    linarith
  let J := (-Complex.I) • U z
  have hs := central_split h z hz hzz
  have hpair := double_sector hs.1 hs.2
  obtain ⟨G,hG⟩ := Amplify.quotient_hom d hd F (by decide : 0 < 2)
  refine ⟨_,_,map_sector G hpair,?_⟩
  intro u
  change 6 * matrixUltratrace _ _ F (G (double (cut P J * U u) (cut P (-J) * U u))) = _
  rw [hG,Nat.cast_ofNat,double_trace hd]
  have hi := hr (z*u)
  rw [hzt,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub] at hi
  have he (x : MQ d F) : matrixUltratrace d hd F (cut P x * U u) =
      (1/2:ℂ) * (matrixUltratrace d hd F (U u) + matrixUltratrace d hd F (x * U u)) := by
    unfold cut
    rw [smul_mul_assoc,add_mul,(h.2.2.1 u).left,matrixUltratrace_smul,matrixUltratrace_add]
  have hn (x : MQ d F) : matrixUltratrace d hd F (-x) = -matrixUltratrace d hd F x :=
    map_neg (matrixUltratraceLinear d hd F) x
  rw [he,he,neg_mul,hn]
  unfold J
  rw [smul_mul_assoc,← h.2.2.2,matrixUltratrace_smul]
  exact trace_identity _ _ _ (hr u) hi

end Orientation
open Orientation

/-- Lemma 17.1 up to the construction of a complex trace preserving
representation of the given countable group in a nonzero corner. -/
theorem triple_complex_representation {A Γ : Type*} [Ring A] [StarRing A]
    [Algebra ℂ A] [StarModule ℂ A] [Monoid Γ] [Countable Γ]
    (ρ : Γ →* unitary A) (z : Γ) (hz : ∀ u, z*u=u*z)
    (hρ : (ρ z).val = Complex.I • (1 : A))
    (τ : A →ₗ[ℂ] ℂ) (hτ : τ 1 = 1) (hs : ∀ x, τ (star x) = star (τ x))
    (ha : ∀ (n : ℕ) (P : Fin n → M3 A), (∀ i, IsStarProjection (P i)) →
      MatrixApproximable (fun i j => ((∑ l, τ ((P i * P j) l l)) / 3).re)) :
    ∃ (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
      (Q : MQ d (hyperfilter ℕ)) (V : Γ → MQ d (hyperfilter ℕ)),
      IsStarProjection Q ∧ matrixUltratrace d hd (hyperfilter ℕ) Q = 1/6 ∧ V 1 = Q ∧
      (∀ u, Arrow Q Q (V u)) ∧ (∀ u v, V (u*v) = V u * V v) ∧
      ∀ u, 6 * matrixUltratrace d hd (hyperfilter ℕ) (V u) = τ (ρ u).val := by
  let σ := Complex.reLm.comp (τ.restrictScalars ℝ)
  have hs1 : σ 1 = 1 := congrArg Complex.re hτ
  have hss (a : A) : σ (star a) = σ a := by
    change (τ (star a)).re = (τ a).re
    rw [hs]
    rfl
  have hh (n : ℕ) (P : Fin n → M3 A) (hp : ∀ i, IsStarProjection (P i)) :
      MatrixApproximable (fun i j => (∑ l, σ ((P i * P j) l l)) / 3) := by
    have he (i j) : ((∑ l, τ ((P i * P j) l l)) / 3).re =
        (∑ l, σ ((P i * P j) l l)) / 3 := by
      rw [show (3:ℂ) = ((3:ℝ):ℂ) by norm_num, Complex.div_ofReal_re,Complex.re_sum]
      rfl
    simpa only [he] using ha n P hp
  obtain ⟨d,hd,P,U,hp,ht,h1,harr,hm,hr⟩ := triple_real_representation ρ σ hs1 hss hh
  have ht' : matrixUltratrace d hd (hyperfilter ℕ) P = 1/3 := by
    have him := matrixUltratrace_gram_im d hd (hyperfilter ℕ) P
    rw [hp.isSelfAdjoint.star_eq,hp.isIdempotentElem.eq] at him
    apply Complex.ext
    · simpa using (show (matrixUltratrace d hd (hyperfilter ℕ) P).re=1/3 from ht)
    · simpa using him
  have hτ1 : τ (ρ 1).val = 1 := by rw [map_one]; exact hτ
  have hτz (u : Γ) : τ (ρ (z*u)).val = Complex.I * τ (ρ u).val := by
    rw [map_mul]
    change τ ((ρ z).val * (ρ u).val) = _
    rw [hρ,smul_mul_assoc,one_mul,map_smul,smul_eq_mul]
  obtain ⟨Q,V,hV,hc⟩ := lift_complex hd (P := P) (U := U) ⟨hp,h1,harr,hm⟩ ht'
    z hz (fun u => τ (ρ u).val) hτ1 hτz hr
  refine ⟨fun i => 2*d i,fun i => Nat.mul_pos (by decide : 0 < 2) (hd i),Q,V,hV.1,?_,hV.2.1,hV.2.2.1,hV.2.2.2,hc⟩
  have he := hc 1
  rw [hV.2.1,hτ1] at he
  rw [eq_div_iff (by norm_num : (6:ℂ) ≠ 0),mul_comm]
  exact he

end SynchronousBinary.Tsirelson
