import SynchronousBinary.Six.Analysis.SixShortPathOrder

/-! Vanishing of the positive part on short components, after factoring
out the square root of the site masses on both sides. The factors may be
singular. The edge contraction is allowed to have two different projections
at its ends, with no hypothesis that they commute. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Path.ShortPath
open Finset Matrix Real Coefficient BlockTrace ClockIntegral
open scoped Real CStarAlgebra ComplexOrder Matrix Classical
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {m : ℕ}

lemma mass_nonneg {x : ℝ} (x0 : 0<x) (x1 : x≤1) : 0≤mass x := div_nonneg (sub_nonneg.mpr (pow_le_one₀ x0.le x1)) x0.le
lemma mass_strict {x : ℝ} (x0 : 0<x) (x1 : x<1) : 0<mass x := div_pos (sub_pos.mpr (pow_lt_one₀ x0.le x1 (by decide : 2≠0))) x0
lemma mass_decay {x γ : ℝ} (x0 : 0<x) (g : 1≤γ) : mass (γ*x)≤mass x := by
  have gp := zero_lt_one.trans_le g; have le : x≤γ*x := le_mul_of_one_le_left x0.le g
  rw [mass_eq (mul_pos gp x0).ne',mass_eq x0.ne']; exact sub_le_sub ((inv_le_inv₀ (mul_pos gp x0) x0).mpr le) le

/-- The normalized incoming weight on the retained part of the previous
site is a contraction. The `mass=0` case is not cancelled by inversion. -/
lemma edge_contraction {γ x y d : ℝ} (g : 1≤γ) (x0 : 0<x) (x1 : x≤1) (y1 : y≤1) (step : y=γ*x) :
    let f := Real.sqrt (mass y)/Real.sqrt (mass x)*Real.sqrt (1-(d/y)^2)
    |f|≤1 ∧ Real.sqrt (mass x)*f*Real.sqrt (mass y)=Coefficient.edge y d := by
  have y0 := step ▸ mul_pos (zero_lt_one.trans_le g) x0; have mx := mass_nonneg x0 x1; have my := mass_nonneg y0 y1; have dec : mass y≤mass x := step ▸ mass_decay x0 g
  have ry := Real.sqrt_nonneg (mass y); have rx := Real.sqrt_nonneg (mass x); have rd := Real.sqrt_nonneg (1-(d/y)^2); have r1 : Real.sqrt (1-(d/y)^2)≤1 := Real.sqrt_le_one.mpr (by linarith only [sq_nonneg (d/y)])
  by_cases z : mass x=0
  · have zy : mass y=0 := le_antisymm (dec.trans_eq z) my; simp [z,zy,Coefficient.edge]
  · have xp : 0<Real.sqrt (mass x) := Real.sqrt_pos.mpr (lt_of_le_of_ne mx (Ne.symm z))
    have le : Real.sqrt (mass y)/Real.sqrt (mass x)≤1 := (div_le_one xp).mpr (Real.sqrt_le_sqrt dec)
    dsimp only; rw [abs_of_nonneg (mul_nonneg (div_nonneg ry xp.le) rd)]; constructor
    · exact (mul_le_of_le_one_right (div_nonneg ry xp.le) r1).trans le
    · dsimp only [Coefficient.edge]; rw [show Real.sqrt (mass x)*(Real.sqrt (mass y)/Real.sqrt (mass x)*Real.sqrt (1-(d/y)^2))*Real.sqrt (mass y)=(Real.sqrt (mass y))^2*Real.sqrt (1-(d/y)^2) by field_simp,Real.sq_sqrt my]

/-- A diagonal matrix of arbitrary self-adjoint site factors conjugates the
short contraction path. No sign of an off-diagonal operator is required. -/
theorem factored_nonpositive (b D : Fin m→A) (ctr : ∀ i,‖b i‖≤1) (sa : ∀ i,IsSelfAdjoint (D i)) {θ : ℝ} (t0 : 0≤θ) (tπ : θ≤π/8) (short : m≤7) :
    let H := block (upper b+star (upper b))-(2*cos θ) • (1:Block (Fin m) A)
    block (Matrix.diagonal D)*H*block (Matrix.diagonal D) ≤0 := by
  let R := block (Matrix.diagonal D); have sr : IsSelfAdjoint R := by
    change block ((Matrix.diagonal D)ᴴ)=block (Matrix.diagonal D); rw [Matrix.diagonal_conjTranspose]; congr 2; funext i; exact (sa i).star_eq
  have cosle : cos (π/(m+1))≤cos θ := by
    apply Real.cos_le_cos_of_nonneg_of_le_pi t0 (by apply div_le_self Real.pi_pos.le; linarith only [Nat.cast_nonneg (α:=ℝ) m])
    apply tπ.trans; apply div_le_div_of_nonneg_left Real.pi_pos.le (by positivity); have n : (m:ℝ)≤7 := by exact_mod_cast short
    linarith
  have le := (adjacency_order b ctr).trans (smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_left cosle (by norm_num : 0≤(2:ℝ))) zero_le_one)
  have order := sr.conjugate_le_conjugate (sub_nonpos.mpr le); simpa only [mul_zero,zero_mul] using order

lemma short_positive_zero (b D : Fin m→A) (ctr : ∀ i,‖b i‖≤1) (sa : ∀ i,IsSelfAdjoint (D i)) {θ : ℝ} (t0 : 0≤θ) (tπ : θ≤π/8) (short : m≤7) :
    let H := block (upper b+star (upper b))-(2*cos θ) • (1:Block (Fin m) A)
    (block (Matrix.diagonal D)*H*block (Matrix.diagonal D))⁺=0 := by
  have e := factored_nonpositive b D ctr sa t0 tπ short
  exact (CFC.posPart_eq_zero_iff _ (by simpa only [neg_neg] using (neg_nonneg.mpr e).isSelfAdjoint.neg)).mpr e

end SynchronousBinary.Six.Path.ShortPath
