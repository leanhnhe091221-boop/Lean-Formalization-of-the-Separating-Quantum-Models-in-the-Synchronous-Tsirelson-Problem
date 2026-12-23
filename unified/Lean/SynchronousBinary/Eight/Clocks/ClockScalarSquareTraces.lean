import SynchronousBinary.Eight.Clocks.ClockScalarIdentities
import SynchronousBinary.Eight.Clocks.ClockMomentDefinitions

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ClockScalar
variable {I : Type*} [Fintype I] [DecidableEq I]

def traceLinearMap : Matrix (I ⊕ I) (I ⊕ I) ℂ →ₗ[ℂ] ℂ where
  toFun := trace
  map_add' M N := by simp [trace,Matrix.trace_add,add_div]
  map_smul' z M := by simp [trace,Matrix.trace_smul,smul_eq_mul]; ring

theorem trace_pair_equal (x : I → ℝ) (π : I ≃ I) : trace (p x π)=trace (q x π) := by
  simp [trace,p,q,plane_trace,add_comm]

theorem difference_plane (x : I → ℝ) (π : I ≃ I) (hx : ∀ i, 0≤x i)
    (hx1 : ∀ i, x i≤1) : p x π-q x π=plane π (fun i => (x i:ℂ)) 0 0 (fun i => -(x i:ℂ)) := by
  ext i j
  cases i <;> cases j <;> simp [p,q,plane] <;> split_ifs <;>
    simp_all [(coefficients _ (hx _) (hx1 _)).1,(coefficients _ (hx _) (hx1 _)).2] <;> ring

theorem difference_square_trace (x : I → ℝ) (π : I ≃ I) (hx : ∀ i, 0≤x i)
    (hx1 : ∀ i, x i≤1) :
    trace ((p x π-q x π)*(p x π-q x π))=2*trace (Y x*Y x) := by
  rw [difference_plane x π hx hx1,Y_plane x π]
  simp only [plane_mul,trace,plane_trace,Pi.zero_apply,mul_zero,zero_mul,add_zero,zero_add,neg_mul,mul_neg,neg_neg]
  rw [Finset.sum_add_distrib]
  ring

theorem clock_linear_negative (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (r : ℝ)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1)
    (hrec : ∀ i, x (π.symm i)=2*x i-r*(if e i then 1 else 0)) :
    (2:ℂ) • (p x (Equiv.refl I)-q x (Equiv.refl I))-(p x π-q x π)-(r:ℂ) • B e= -Y x := by
  rw [difference x _ hx hx1,difference x π hx hx1,recurrence x π e r hrec]
  module

end SynchronousBinary.ClockScalar
