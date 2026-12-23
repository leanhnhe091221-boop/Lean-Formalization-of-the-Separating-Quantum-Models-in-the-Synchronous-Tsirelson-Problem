import SynchronousBinary.Eight.Clocks.ClockEigenDigits
import Mathlib.Algebra.Star.Unitary

/-! Iterating the constructed unitary produces the clock's eigenprojections. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ClockDynamics
open scoped ComplexOrder
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem clock_eigen_orbit (τ : A →ₚ[ℂ] ℂ) (hf : ∀ a, τ (star a*a)=0 → a=0)
    (E B A₀ X U L : A) (hE : IsStarProjection E) (hB : IsStarProjection B)
    (hBE : B≤E) (hX : 0≤X) (hXE : X≤E) (hc : Commute B X)
    (hUE : Commute U E) (hAU : A₀*U=U*X)
    (r : ℝ) (hr : 1<r) (hrec : X=(2:ℝ) • A₀-r • B)
    (x : ℕ → ℝ) (e : ℕ → Bool) (hx : ∀ n, 0<x n) (hx1 : ∀ n, x n≤1)
    (hscalar : ∀ n, x (n+1)=2*x n-r*(if e n then 1 else 0)) (hx0 : x 0=1)
    (hEL : E*L=L) (hAL : A₀*L=L) :
    ∀ n, E*(U^n*L)=U^n*L ∧ A₀*(U^n*L)=x n • (U^n*L) ∧
      B*(U^n*L)=(if e n then U^n*L else 0) := by
  have heig : ∀ n, E*(U^n*L)=U^n*L ∧ A₀*(U^n*L)=x n • (U^n*L) := by
    intro n
    induction n with
    | zero => simpa only [pow_zero,one_mul,hx0,one_smul] using And.intro hEL hAL
    | succ n ih =>
      have hd := clock_eigen_digit τ hf E B A₀ X (U^n*L) hE hB hBE hX hXE hc
        r (x n) (x (n+1)) hr (hx (n+1)) (hx1 (n+1)) (e n) (hscalar n) hrec ih.1 ih.2
      constructor
      · calc
          _=E*(U*(U^n*L)) := by rw [pow_succ',mul_assoc]
          _=U*(E*(U^n*L)) := by rw [←mul_assoc E,hUE.symm.eq,mul_assoc]
          _=U^(n+1)*L := by rw [ih.1,pow_succ',mul_assoc]
      · calc
          _=A₀*(U*(U^n*L)) := by rw [pow_succ',mul_assoc]
          _=U*(X*(U^n*L)) := by rw [←mul_assoc A₀,hAU,mul_assoc]
          _=x (n+1) • (U^(n+1)*L) := by rw [hd.2,mul_smul_comm,pow_succ',mul_assoc]
  intro n
  have hd := clock_eigen_digit τ hf E B A₀ X (U^n*L) hE hB hBE hX hXE hc
    r (x n) (x (n+1)) hr (hx (n+1)) (hx1 (n+1)) (e n) (hscalar n) hrec (heig n).1 (heig n).2
  exact ⟨(heig n).1,(heig n).2,hd.1⟩

theorem unitary_orbit_projection (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (E U L : A) (hE : IsStarProjection E) (hL : IsStarProjection L)
    (hEL : E*L=L) (hUE : Commute U E) (hUi : star U*U=1) (hUf : U*star U=1) :
    ∀ n, IsStarProjection (U^n*L*star (U^n)) ∧ U^n*L*star (U^n)≤E ∧
      τ (U^n*L*star (U^n))=τ L := by
  intro n
  have hUn : star (U^n)*(U^n)=1 := Unitary.star_mul_self_of_mem
    ((unitary A).pow_mem (Unitary.mem_iff.mpr ⟨hUi,hUf⟩) n)
  have hP : IsStarProjection (U^n*L*star (U^n)) := by
    constructor
    · show (U^n*L*star (U^n))*(U^n*L*star (U^n))=U^n*L*star (U^n)
      calc
        _=U^n*(L*(star (U^n)*U^n)*L)*star (U^n) := by noncomm_ring
        _=_ := by rw [hUn,mul_one,hL.isIdempotentElem.eq]
    · simp only [IsSelfAdjoint,star_mul,star_star,hL.isSelfAdjoint.star_eq,mul_assoc]
  have hEP : E*(U^n*L*star (U^n))=U^n*L*star (U^n) := by
    calc
      _=(E*U^n)*L*star (U^n) := by noncomm_ring
      _=U^n*L*star (U^n) := by rw [(hUE.pow_left n).symm.eq,mul_assoc (U^n) E,hEL]
  refine ⟨hP,(hP.le_iff_mul_eq_right hE).mpr hEP,?_⟩
  rw [htr,←mul_assoc,hUn,one_mul]

theorem eigenprojections_orthogonal (A₀ P Q : A) (hA : IsSelfAdjoint A₀)
    (hP : IsStarProjection P) (x y : ℝ) (hxy : x≠y)
    (hAP : A₀*P=x • P) (hAQ : A₀*Q=y • Q) : P*Q=0 := by
  have hPA : P*A₀=x • P := by
    simpa only [star_mul,star_smul,star_trivial,hA.star_eq,hP.isSelfAdjoint.star_eq] using congrArg star hAP
  have he : x • (P*Q)=y • (P*Q) := by
    calc
      _=(P*A₀)*Q := by rw [hPA,smul_mul_assoc]
      _=P*(A₀*Q) := mul_assoc _ _ _
      _=_ := by rw [hAQ,mul_smul_comm]
  apply smul_right_injective A (sub_ne_zero.mpr hxy)
  simp only [sub_smul,he,sub_self,smul_zero]

end SynchronousBinary.ClockDynamics
