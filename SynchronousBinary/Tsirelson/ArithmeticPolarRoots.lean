import SynchronousBinary.Tsirelson.ArithmeticPole

/-! Passing from analytic labels in the reciprocal chart to the full
multivariate specialization theorem. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Filter Topology Polynomial

variable {ι J : Type*}

theorem rootBlock.scale (s : Finset ι) (z : ι → ℂ) (r : ℂ) (j : ℕ) :
    (rootBlock s (fun i => r * z i)).coeff j = r^(s.card-j) * (rootBlock s z).coeff j := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty => simp [rootBlock]
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi,rootBlock.insert _ _ hi,rootBlock.insert _ _ hi,
      sub_mul,sub_mul,coeff_sub,coeff_sub,coeff_C_mul,coeff_C_mul]
    cases j with
    | zero =>
      rw [coeff_X_mul_zero,coeff_X_mul_zero,ih,Nat.sub_zero,Nat.sub_zero,pow_succ]
      ring
    | succ j =>
      rw [coeff_X_mul,coeff_X_mul,ih,ih,Nat.succ_sub_succ_eq_sub]
      by_cases hj : j < s.card
      · rw [show s.card-j = s.card-(j+1)+1 by omega,pow_succ]
        ring
      have hz : (rootBlock s z).coeff (j+1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [rootBlock.degree]; omega)
      rw [hz]
      ring

variable [Fintype J]

theorem rootBlock.analytic (s : Finset ι) (g : ι → (J → ℂ) → ℂ)
    (hg : ∀ i, AnalyticAt ℂ (g i) 0) (j : ℕ) :
    AnalyticAt ℂ (fun x => (rootBlock s (fun i => g i x)).coeff j) 0 := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty =>
    simp only [rootBlock,Finset.prod_empty]
    exact analyticAt_const
  | @insert i s hi ih =>
    simp only [rootBlock.insert s i hi,sub_mul,coeff_sub,coeff_C_mul]
    cases j with
    | zero =>
      simp only [coeff_X_mul_zero]
      exact analyticAt_const.sub ((hg i).mul (ih 0))
    | succ j =>
      simp only [coeff_X_mul]
      exact (ih j).sub ((hg i).mul (ih (j+1)))

variable [Fintype ι]

theorem polar_block_constants (D : ℕ) (z : Parameters J → ℕ → ι → ℂ)
    (hz : ∀ i, PolarSlices D (fun b n => z b n i)) : BlockConstants z := by
  choose g hg he using hz
  intro s j
  have h : PolarSlices (D * (s.card-j)) (fun b n => (rootBlock s (z b n)).coeff j) := by
    refine ⟨_,rootBlock.analytic s g hg j,?_⟩
    intro b
    filter_upwards [eventually_all.mpr fun i => he i b] with n hn
    rw [show z b n = fun i => (n : ℂ)^D * g i ((n : ℂ)⁻¹ • complexVector b) from
      _root_.funext hn,rootBlock.scale s (fun i => g i ((n : ℂ)⁻¹ • complexVector b)),pow_mul]
  exact h.constant

/-- Integer specialization on an arbitrary lattice coset, subject to
a nonzero polynomial exclusion. Analyticity of the rescaled roots is
required only near one fixed direction at infinity. -/
theorem irreducible_polar [Nonempty ι]
    (P : Polynomial (RationalParameters J)) (hP : P.Monic) (hi : Irreducible P)
    (F : Parameters J → ℤ[X]) (hF : ∀ b, (F b).Monic)
    (heval : ∀ b, (F b).map (algebraMap ℤ ℚ) = P.map (evalAt b))
    (d : Parameters J) (D : ℕ) (z : Parameters J → ℕ → ι → ℂ)
    (hz : ∀ i, PolarSlices D (fun b n => z b n i))
    (hsplit : ∀ a, ∀ᶠ n in atTop,
      (F (affinePoint a d n)).map (Int.castRingHom ℂ) = rootBlock Finset.univ (z a n))
    (E : RationalParameters J) (hE : E ≠ 0) (m : ℕ) (hm : 0 < m) :
    ∃ b : Parameters J, (∀ j, b j ≡ 1 [MOD m]) ∧ evalAt b E ≠ 0 ∧
      Irreducible ((F b).map (algebraMap ℤ ℚ)) ∧
      ((F b).map (algebraMap ℤ ℚ)).natDegree = Fintype.card ι :=
  irreducible_coset P hP hi F hF heval d z (fun a i => (hz i).meromorphic a) hsplit
    (polar_block_constants D z hz) E hE m hm

end SynchronousBinary.Tsirelson.Word
