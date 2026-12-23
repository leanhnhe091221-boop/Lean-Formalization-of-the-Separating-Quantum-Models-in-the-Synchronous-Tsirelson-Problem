import SynchronousBinary.Eight.Clocks.ClockScalarPlanes
import SynchronousBinary.Eight.Clocks.Clock

/-! The exact identities of the six scalar projections, Lemma clock-data. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ClockScalar
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

@[simp] theorem digit_sq (e : Bool) : digit e*digit e=digit e := by cases e <;> simp [digit]
@[simp] theorem star_digit (e : Bool) : star (digit e)=digit e := by cases e <;> simp [digit]
@[simp] theorem conj_digit (e : Bool) : (starRingEnd ℂ) (digit e)=digit e := star_digit e

theorem B_plane (e : I → Bool) (π : I ≃ I) :
    B e=plane π (fun i => digit (e (π i))) 0 0 0 := by
  ext i j
  cases i <;> cases j <;> simp [B,plane,Matrix.diagonal] <;> split_ifs <;> simp_all

theorem Y_plane (x : I → ℝ) (π : I ≃ I) :
    Y x=plane π 0 0 0 (fun i => (x i:ℂ)) := by
  ext i j
  cases i <;> cases j <;> simp [Y,plane,Matrix.diagonal] <;> split_ifs <;> simp_all

theorem endpoint_plane (i₀ : I) (π : I ≃ I) :
    endpoint i₀=plane π 0 0 0 (fun i => if i=i₀ then 1 else 0) := by
  ext i j
  cases i <;> cases j <;> simp [endpoint,plane,Matrix.diagonal] <;> split_ifs <;> simp_all

theorem Z_plane (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (i₀ : I) :
    Z x π e i₀=plane π
      (fun i => digit (e (π i))*s (x i)^2)
      (fun i => digit (e (π i))*c (x i)*s (x i))
      (fun i => digit (e (π i))*c (x i)*s (x i))
      (fun i => digit (e (π i))*c (x i)^2+(if i=i₀ then 1 else 0)) := by
  rw [Z,J_diagonal,endpoint_plane i₀ π,plane_add]
  simp
  rfl

theorem difference (x : I → ℝ) (π : I ≃ I) (hx : ∀ i, 0≤x i)
    (hx1 : ∀ i, x i≤1) : p x π-q x π=A x π-Y x := by
  rw [Y_plane x π]
  ext i j
  cases i <;> cases j <;> simp [p,q,A,plane] <;> split_ifs <;>
    simp_all [coefficients, hx, hx1]
  all_goals ring

theorem recurrence (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (r : ℝ)
    (hrec : ∀ i, x (π.symm i)=2*x i-r*(if e i then 1 else 0)) :
    A x π=(2:ℂ) • A x (Equiv.refl I)-(r:ℂ) • B e := by
  ext i j
  cases i <;> cases j <;> simp [A,B,plane,Matrix.diagonal] <;> split_ifs <;> simp_all
  all_goals simp [digit,apply_ite,mul_ite] <;> split_ifs <;> simp_all

theorem B_projection (e : I → Bool) : IsStarProjection (B e) := by
  constructor
  · change B e*B e=B e
    simp only [B,Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    cases i <;> simp
  · change star (B e)=B e
    ext i j
    cases i <;> cases j <;> simp [B,Matrix.star_apply,Matrix.diagonal] <;> split_ifs <;> simp_all

theorem endpoint_digit (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (r : ℝ)
    (hr : 1<r) (hx1 : ∀ i, x i≤1)
    (hrec : ∀ i, x (π.symm i)=2*x i-r*(if e i then 1 else 0))
    (i₀ : I) (h₀ : x i₀=1) : e (π i₀)=false := by
  apply clock_endpoint_predecessor r (x (π i₀)) (e (π i₀)) hr (hx1 _)
  simpa [h₀] using hrec (π i₀)

theorem Z_projection (x : I → ℝ) (π : I ≃ I) (e : I → Bool)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1) (i₀ : I)
    (h₀ : x i₀=1) (he : e (π i₀)=false) : IsStarProjection (Z x π e i₀) := by
  constructor
  · change Z x π e i₀*Z x π e i₀=Z x π e i₀
    rw [Z_plane,plane_mul]
    congr 1 <;> funext i
    all_goals
      by_cases hi : i=i₀
      · subst i
        simp [he,digit,h₀,c,s]
      · have h : c (x i)^2+s (x i)^2=1 := by
          rw [(coefficients _ (hx i) (hx1 i)).1,(coefficients _ (hx i) (hx1 i)).2]; ring
        cases e (π i) <;> simp [digit,hi]
        first | linear_combination c (x i)^2*h | linear_combination c (x i)*s (x i)*h | linear_combination s (x i)^2*h
  · change star (Z x π e i₀)=Z x π e i₀
    rw [Z_plane,plane_star]
    simp [star_mul,mul_comm]

theorem qZ (x : I → ℝ) (π : I ≃ I) (e : I → Bool)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1) (i₀ : I) (h₀ : x i₀=1) :
    q x π*Z x π e i₀=Z x π e i₀ := by
  rw [q,Z_plane,plane_mul]
  congr 1 <;> funext i
  all_goals
    by_cases hi : i=i₀
    · subst i
      simp [h₀,c,s]
    · have h : c (x i)^2+s (x i)^2=1 := by
        rw [(coefficients _ (hx i) (hx1 i)).1,(coefficients _ (hx i) (hx1 i)).2]; ring
      try simp only [hi,ite_false,add_zero]
      first
      | linear_combination digit (e (π i))*c (x i)^2*h
      | linear_combination digit (e (π i))*c (x i)*s (x i)*h
      | linear_combination digit (e (π i))*s (x i)^2*h

theorem BZ (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (i₀ : I) :
    B e*Z x π e i₀=B e*q x π := by
  rw [B_plane e π,Z_plane,q,plane_mul,plane_mul]
  congr 1 <;> funext i <;> simp [←mul_assoc]

theorem trace_Z (x : I → ℝ) (π : I ≃ I) (e : I → Bool)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1) (i₀ : I) :
    trace (Z x π e i₀)=trace (B e)+1/(2*Fintype.card I:ℂ) := by
  have ht : Matrix.trace (Z x π e i₀)=Matrix.trace (B e)+1 := by
    rw [Z_plane,plane_trace,B_plane e π,plane_trace]
    have he (i : I) : digit (e (π i))*s (x i)^2+
        (digit (e (π i))*c (x i)^2+(if i=i₀ then 1 else 0))=
        digit (e (π i))+(if i=i₀ then 1 else 0) := by
      rw [(coefficients _ (hx i) (hx1 i)).1,(coefficients _ (hx i) (hx1 i)).2]
      ring
    simp only [he,Pi.zero_apply,add_zero,Finset.sum_add_distrib]
    simp
  simp only [trace,ht,add_div]

theorem trace_Z_levels (x : I → ℝ) (π : I ≃ I) (e : I → Bool)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1) (i₀ : I) (h₀ : x i₀=1) :
    trace (Z x π e i₀*(A x π+Y x))=
      trace (B e*A x π)+1/(2*Fintype.card I:ℂ) := by
  have ht : Matrix.trace (Z x π e i₀*(A x π+Y x))=
      Matrix.trace (B e*A x π)+1 := by
    rw [Z_plane,Y_plane x π,A,plane_add,plane_mul,plane_trace,B_plane e π,plane_mul,plane_trace]
    simp only [Pi.add_apply,Pi.zero_apply,zero_add,add_zero,mul_zero,zero_mul]
    have he (i : I) : digit (e (π i))*s (x i)^2*(x i:ℂ)+
        (digit (e (π i))*c (x i)^2+(if i=i₀ then 1 else 0))*(x i:ℂ)=
        digit (e (π i))*(x i:ℂ)+(if i=i₀ then 1 else 0)*(x i:ℂ) := by
      rw [(coefficients _ (hx i) (hx1 i)).1,(coefficients _ (hx i) (hx1 i)).2]
      ring
    simp only [he,Finset.sum_add_distrib,ite_mul,one_mul,zero_mul]
    simp [h₀]
  simp only [trace,ht,add_div]

end SynchronousBinary.ClockScalar
