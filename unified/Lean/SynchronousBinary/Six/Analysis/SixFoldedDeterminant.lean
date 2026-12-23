import SynchronousBinary.Six.Geometry.SixDeterminantSeries

/-! The imaginary-axis interaction used by the scaling lemma is exactly
the Fuglede--Kadison logarithm of the folded, generally nonnormal return
operator. The logarithmic series is not a substitute definition here. -/
noncomputable section
namespace SynchronousBinary.Six.Path.Dispersion
open ClockIntegral LogTrace Real Set MeasureTheory
open scoped Real CStarAlgebra ComplexOrder
variable {I J : Type} [Fintype I] [Fintype J]

theorem folded_integrand {θ y : ℝ} (h0 : 0<θ) (hπ : θ<π/2) (hy : 0<y) (p : I→ℕ) (q : J→ℕ) (pp : ∀ i,0<p i) (qp : ∀ j,0<q j)
    (M : Kernel.Model I J) [PartialOrder M.A] [StarOrderedRing M.A] (cyc : ∀ a b,M.trace (a*b)=M.trace (b*a)) (herm : ∀ a,M.trace (star a)=M.trace a) :
    let τ : M.A →L[ℝ] ℝ := ⟨M.trace,M.cont⟩
    determinant τ (1-axisRound θ p q M y)= -(∑' n : ℕ,term M.trace (axisRound θ p q M) n y) := by
  have small := (zeta_spec h0 hπ hy).2.1
  let r := ‖zeta θ y‖; have r0 : 0≤r := norm_nonneg _
  have bound {V : Type} [Fintype V] (F : Resolution V M.A) (f : V→ℕ) (hp : ∀ i,0<f i) : ‖diagonalField F (fun i=>(zeta θ y)^(2*f i))‖≤r := by
    apply (diagonal_contraction F _).trans ((pi_norm_le_iff_of_nonneg r0).mpr ?_); intro i; rw [norm_pow]; apply pow_le_of_le_one r0 small.le; have := hp i; omega
  apply determinant_series _ cyc herm; change ‖_*_‖<1
  exact ((norm_mul_le ..).trans (mul_le_mul (bound M.F p pp) (bound M.E q qp) (norm_nonneg _) r0)).trans_lt ((mul_le_of_le_one_right r0 small.le).trans_lt small)

theorem interaction_eq_fk {θ : ℝ} (h0 : 0<θ) (hπ : θ<π/2) (p : I→ℕ) (q : J→ℕ) (pp : ∀ i,0<p i) (qp : ∀ j,0<q j)
    (M : Kernel.Model I J) [PartialOrder M.A] [StarOrderedRing M.A] (cyc : ∀ a b,M.trace (a*b)=M.trace (b*a)) (herm : ∀ a,M.trace (star a)=M.trace a) :
    let τ : M.A →L[ℝ] ℝ := ⟨M.trace,M.cont⟩
    interaction θ p q M=∫ y in Ioi 0,determinant τ (1-axisRound θ p q M y) := by
  dsimp only [interaction]; rw [←integral_neg]; apply setIntegral_congr_fun measurableSet_Ioi; intro y hy
  exact (folded_integrand h0 hπ hy p q pp qp M cyc herm).symm

end SynchronousBinary.Six.Path.Dispersion
