import Mathlib.RingTheory.AlgebraicIndependent.Basic
import SynchronousBinary.Tsirelson.PermuteRatio
import SynchronousBinary.Tsirelson.PermuteGrid
import SynchronousBinary.Tsirelson.PermuteRay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Leading homogeneous parts of a rational expression for a ratio
of two coefficients. The choice of sign of the mixed entries is
included in the definition of the input matrix. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Permute
open MvPolynomial
set_option maxHeartbeats 1300000

variable {ι L K : Type*} [Field L] [Field K] [CharZero L] [CharZero K]

def limitValue (r m : ι → L) (f : Option (Fin 8) → ι) (i : Fin 8) :=
  m (f (some i)) * reciprocal r f i + m (f (some 7)) * reciprocal r f 7

def squareValue (r m : ι → L) (b : ι → ι → L)
    (f : Option (Fin 8) → ι) (i : Fin 8) :=
  limitValue r m f i + b (f (some i)) (f (some 7))

def RatioRel (r m : ι → L) (b : ι → ι → L)
    (f : Option (Fin 8) → ι) (i j : Fin 8) (P Q : MvPolynomial (Fin 8) ℚ) :=
  aeval (reciprocal r f) P * squareValue r m b f j =
    aeval (reciprocal r f) Q * squareValue r m b f i

variable {f : Option (Fin 8) → ι} {i j : Fin 8} {P Q : MvPolynomial (Fin 8) ℚ}

private theorem ratioRel_map (φ : L →ₐ[ℚ] K) {r m : ι → L} {b : ι → ι → L} :
    RatioRel (fun k => φ (r k)) (fun k => φ (m k)) (fun k l => φ (b k l)) f i j P Q ↔
    RatioRel r m b f i j P Q := by
  unfold RatioRel
  have hi : Function.Injective (fun t => φ t) := φ.injective
  rw [← hi.eq_iff]
  simp only [comp_aeval_apply,map_mul,squareValue,limitValue,reciprocal,map_add,map_sub,map_inv₀]
  rfl

variable {r m : ι → ℝ} {b : ι → ι → ℝ}

private theorem ratioRel_lift {B : Subfield ℝ} (s a : ι → B) (c : ι → ι → B)
    (hs : ∀ k, (s k : ℝ) = r k) (ha : ∀ k, (a k : ℝ) = m k)
    (hc : ∀ k l, (c k l : ℝ) = b k l) :
    RatioRel s a c f i j P Q ↔ RatioRel r m b f i j P Q := by
  let φ : B →ₐ[ℚ] ℝ := { B.subtype with commutes' := by intro q; simp }
  rw [← ratioRel_map φ,show (fun k => φ (s k)) = r from _root_.funext hs,
    show (fun k => φ (a k)) = m from _root_.funext ha,
    show (fun k l => φ (c k l)) = b from _root_.funext fun k => _root_.funext (hc k)]

theorem RatioScale.preserve (hs : RatioScale r m b) (hr : RatioRel r m b f i j P Q)
    (t : ℚ) (ht : t ≠ 0) :
    RatioRel (fun k => (t : ℝ) * r k) (fun k => (t : ℝ) * m k)
      (fun k l => (t : ℝ) * b k l) f i j P Q := by
  obtain ⟨L,s,a,c,he,ha,hc,σ,hσ,hσa,hσc⟩ := hs t ht
  have h' := (ratioRel_map σ.toAlgHom).mpr ((ratioRel_lift s a c he ha hc).mpr hr)
  refine (ratioRel_lift _ _ _ ?_ ?_ ?_).mp h'
  · intro k
    change (σ (s k) : ℝ) = (t : ℝ) * r k
    rw [hσ]
    simp [he]
  · intro k
    change (σ (a k) : ℝ) = (t : ℝ) * m k
    rw [hσa]
    simp [ha]
  · intro k l
    change (σ (c k l) : ℝ) = (t : ℝ) * b k l
    rw [hσc]
    simp [hc]

open Polynomial in
theorem RatioScale.ray_identity (hs : RatioScale r m b) (hr : RatioRel r m b f i j P Q) :
    ray (reciprocal r f) P * (Polynomial.C (limitValue r m f j) * Polynomial.X +
      Polynomial.C (b (f (some j)) (f (some 7)))) =
    ray (reciprocal r f) Q * (Polynomial.C (limitValue r m f i) * Polynomial.X +
      Polynomial.C (b (f (some i)) (f (some 7)))) := by
  apply Polynomial.eq_of_infinite_eval_eq
  let u : ℕ → ℝ := fun n => ((n+1 : ℕ) : ℝ)
  have hu : Function.Injective u := fun _ _ he => Nat.succ.inj (Nat.cast_injective he)
  apply (Set.infinite_range_of_injective hu).mono
  rintro _ ⟨n,rfl⟩
  have hn : u n ≠ 0 := by unfold u; positivity
  have h' := hs.preserve hr ((n+1 : ℕ) : ℚ)⁻¹ (inv_ne_zero (by positivity))
  rw [Rat.cast_inv,Rat.cast_natCast] at h'
  let s := fun k => (u n)⁻¹ * r k
  let a := fun k => (u n)⁻¹ * m k
  let c := fun k l => (u n)⁻¹ * b k l
  have he : reciprocal s f = fun k => reciprocal r f k * u n := by
    funext k
    simp only [reciprocal,s,← mul_sub,mul_inv_rev,inv_inv]
  have hc (k) : squareValue s a c f k =
      limitValue r m f k + (u n)⁻¹ * b (f (some k)) (f (some 7)) := by
    simp only [squareValue,limitValue,he,a,c]
    field_simp
  change RatioRel s a c f i j P Q at h'
  unfold RatioRel at h'
  rw [he,hc,hc] at h'
  simp only [Set.mem_ofPred_eq,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C,
    Polynomial.eval_X,ray_eval]
  have aux {A B C D E F : ℝ}
      (h : A * (B + (u n)⁻¹ * C) = D * (E + (u n)⁻¹ * F)) :
      A * (B * u n + C) = D * (E * u n + F) := by
    field_simp at h
    linear_combination h
  exact aux h'

theorem component_ne (hp : P ≠ 0) :
    homogeneousComponent P.totalDegree P ≠ 0 := by
  obtain ⟨d,hd,he⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr hp) (fun s => s.degree)
  have he' : d.degree = P.totalDegree := he.symm
  intro hz
  exact mem_support_iff.mp hd (by
    rw [← if_pos he' (t := coeff d P) (e := 0),← coeff_homogeneousComponent,hz,coeff_zero])

theorem component_eval_ne {x : Fin 8 → ℝ} (hx : AlgebraicIndependent ℚ x)
    (hp : P ≠ 0) : aeval x (homogeneousComponent P.totalDegree P) ≠ 0 :=
  fun he => component_ne hp
    ((algebraicIndependent_iff_injective_aeval.mp hx) (he.trans (map_zero _).symm))

private theorem ray_top {x : Fin 8 → ℝ} {n : ℕ} (h : P.totalDegree ≤ n) (a b : ℝ) :
    (ray x P * (Polynomial.C a * Polynomial.X + Polynomial.C b)).coeff (n+1) =
    aeval x (homogeneousComponent n P) * a := by
  rw [mul_add,Polynomial.coeff_add,← mul_assoc,Polynomial.coeff_mul_X,
    Polynomial.coeff_mul_C,Polynomial.coeff_mul_C,ray_coeff,ray_coeff,
    homogeneousComponent_eq_zero _ _ (Nat.lt_succ_of_le h),map_zero,zero_mul,add_zero]

theorem RatioScale.top (hs : RatioScale r m b) (hr : RatioRel r m b f i j P Q)
    (hx : AlgebraicIndependent ℚ (reciprocal r f)) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hi : limitValue r m f i ≠ 0) (hj : limitValue r m f j ≠ 0) :
    P.totalDegree = Q.totalDegree ∧
    aeval (reciprocal r f) (homogeneousComponent P.totalDegree P) * limitValue r m f j =
    aeval (reciprocal r f) (homogeneousComponent Q.totalDegree Q) * limitValue r m f i := by
  have hu (n : ℕ) (hn : P.totalDegree ≤ n) (hn' : Q.totalDegree ≤ n) :
      aeval (reciprocal r f) (homogeneousComponent n P) * limitValue r m f j =
      aeval (reciprocal r f) (homogeneousComponent n Q) * limitValue r m f i := by
    have he := congrArg (fun p => Polynomial.coeff p (n+1)) (hs.ray_identity hr)
    simpa only [ray_top hn,ray_top hn'] using he
  rcases lt_trichotomy P.totalDegree Q.totalDegree with h|h|h
  · have he := hu _ h.le le_rfl
    rw [homogeneousComponent_eq_zero _ _ h,map_zero,zero_mul] at he
    exact (mul_ne_zero (component_eval_ne hx hq) hi he.symm).elim
  · exact ⟨h,by rw [h]; exact hu _ h.le le_rfl⟩
  · have he := hu _ le_rfl h.le
    rw [homogeneousComponent_eq_zero _ _ h,map_zero,zero_mul] at he
    exact (mul_ne_zero (component_eval_ne hx hp) hj he).elim

end SynchronousBinary.Tsirelson.Permute
