import SynchronousBinary.ShuffleWord.Factor
import SynchronousBinary.Six.Pencils.SixPencilObstruction

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section

/-! Restricting a trace on an amplification to constant diagonal matrices.
The recovered trace determines the trace on every matrix, including when
the representation of the amplification is not faithful. -/
namespace SynchronousBinary.Six
open scoped ComplexOrder
open Matrix

/-- Put the same element of a C⋆-algebra in every diagonal position. -/
def constantDiagonal (J A : Type*) [Fintype J] [DecidableEq J] [CStarAlgebra A] :
    A →⋆ₐ[ℂ] Matrix J J A :=
  { Matrix.scalarAlgHom J ℂ with
    map_star' := fun x => by
      change (Matrix.diagonal (fun _ : J => star x)) =
        (Matrix.diagonal (fun _ : J => x))ᴴ
      ext i j
      by_cases h : i = j
      · subst j
        simp
      · simp [Matrix.diagonal, h, Ne.symm h] }

variable {A J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]

private lemma cyclic_matrix_average [Ring A] (t : Matrix J J A →+ ℂ)
    (cyc : ∀ X Y, t (X*Y) = t (Y*X)) (X : Matrix J J A) :
    (t X).re = (Fintype.card J : ℝ)⁻¹ *
      (∑ i, t (Matrix.diagonal (fun _ => X i i))).re := by
  have diag (x : A) (i j : J) : t (Matrix.single j j x) = t (Matrix.single i i x) := by
    simpa only [Matrix.single_mul_single_same, mul_one, one_mul]
      using cyc (Matrix.single j i x) (Matrix.single i j 1)
  have off (i j : J) (x : A) (h : i ≠ j) : t (Matrix.single i j x) = 0 := by
    have e := cyc (Matrix.single i i 1) (Matrix.single i j x)
    simpa [Matrix.single_mul_single_of_ne, h, Ne.symm h] using e
  have reduced : t X = ∑ i, t (Matrix.single i i (X i i)) := by
    calc
      _ = t (∑ i, ∑ j, Matrix.single i j (X i j)) := congrArg t (Matrix.matrix_eq_sum_single X)
      _ = _ := by
        simp only [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
          (fun j _ ne => off i j _ (Ne.symm ne))
  have repeatDiag (i : J) : t (Matrix.diagonal (fun _ => X i i)) =
      (Fintype.card J : ℂ) * t (Matrix.single i i (X i i)) := by
    rw [← Matrix.sum_single_eq_diagonal, map_sum]
    simp only [diag (X i i) i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [repeatDiag, ← Finset.mul_sum, ← reduced, ← Complex.ofReal_natCast,
    Complex.re_ofReal_mul]
  exact (inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) _).symm

/-- The trace pulled back along a unital star homomorphism from a matrix
algebra is the normalized amplification of its constant-diagonal restriction. -/
theorem amplification_restriction [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (M : FiniteModel) (φ : Matrix J J A →⋆ₐ[ℂ] M.algebra.toStarSubalgebra) :
    ∃ ρ : A →ₚ[ℂ] ℂ, ρ 1 = 1 ∧ (∀ a b, ρ (a*b) = ρ (b*a)) ∧
      (∀ a, (M.trace (φ a)).re = ampTrace ρ a) ∧
      (∀ a, M.trace (φ (Matrix.diagonal (fun _ => a))) = ρ a) := by
  let ψ := φ.comp (constantDiagonal J A)
  let ρ : A →ₚ[ℂ] ℂ :=
    PositiveLinearMap.mk₀ (M.trace.toLinearMap.comp ψ.toAlgHom.toLinearMap)
      (fun _ ha => M.trace.map_nonneg (map_nonneg ψ ha))
  refine ⟨ρ, ?_, ?_, ?_, fun _ => rfl⟩
  · change M.trace (ψ 1) = 1
    rw [map_one, M.normalized]
  · intro a b
    change M.trace (ψ (a*b)) = M.trace (ψ (b*a))
    rw [map_mul ψ, map_mul ψ, M.cyclic]
  · intro X
    let t := M.trace.toLinearMap.toAddMonoidHom.comp φ.toAlgHom.toLinearMap.toAddMonoidHom
    apply cyclic_matrix_average t _ X
    intro a b
    change M.trace (φ (a*b)) = M.trace (φ (b*a))
    rw [map_mul φ, map_mul φ, M.cyclic]

end SynchronousBinary.Six

/-! Select the extreme trace after amplification. The repeated projections
retain the failure of matrix approximation. Restriction to the constant
diagonal then supplies the trace for the original projection family. -/
namespace SynchronousBinary.Six
open scoped ComplexOrder

private lemma amp_repeat {J A : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    [CStarAlgebra A] [PartialOrder A] (σ : A →ₚ[ℂ] ℂ) (a : A) :
    ampTrace σ (Matrix.scalar J a) = (σ a).re := by
  change (Fintype.card J : ℝ)⁻¹ * (∑ i, σ ((Matrix.scalar J a) i i)).re = _
  simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Complex.natCast_re, Complex.mul_re, Complex.natCast_im,
    zero_mul, sub_zero]
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- The source of the encoded triple can be taken to be a factor. Both the
original family for the restricted trace and its diagonal image in the
factor retain the obstruction to matrix approximation. -/
theorem factor_amp {H J I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Fintype J] [DecidableEq J] [Nonempty J] [Fintype I]
    (N : VonNeumannAlgebra H) (σ : N.toStarSubalgebra →ₚ[ℂ] ℂ) (h1 : σ 1 = 1)
    (htr : ∀ a b, σ (a*b) = σ (b*a)) (P : I → N.toStarSubalgebra)
    (proj : ∀ i, IsStarProjection (P i))
    (bad : ¬MatrixApproximable (fun i j => (σ (P i*P j)).re)) :
    ∃ (M : FiniteModel) (φ : Matrix J J N.toStarSubalgebra →⋆ₐ[ℂ] M.algebra.toStarSubalgebra)
      (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ) (Q : I → M.algebra.toStarSubalgebra),
      VonNeumannFactor.IsFactor M.algebra ∧ ρ 1 = 1 ∧
      (∀ a b, ρ (a*b) = ρ (b*a)) ∧ ¬MatrixApproximable (fun i j => (ρ (P i*P j)).re) ∧
      (∀ a, (M.trace (φ a)).re = ampTrace ρ a) ∧ (∀ i, IsStarProjection (Q i)) ∧
      ¬MatrixApproximable (fun i j => (M.trace (Q i*Q j)).re) := by
  obtain ⟨B, ψ, pres⟩ := represent_amp (J := J) N σ h1 htr
  let R (i : I) := ψ (Matrix.scalar J (P i))
  have rp (i : I) : IsStarProjection (R i) :=
    ((proj i).map (constantDiagonal J _)).map ψ
  have initial : ¬MatrixApproximable (fun i j => (B.trace (R i*R j)).re) := by
    simpa only [R, ←map_mul ψ, ←map_mul (Matrix.scalar J), pres, amp_repeat] using bad
  obtain ⟨τ, unit, cyc, obs, ext⟩ := exists_extreme_nonapproximable R B.trace B.normalized B.cyclic initial
  obtain ⟨M, π, fac, preserved⟩ := factor_of_extreme_trace τ unit cyc ext
  let φ := π.comp ψ
  let Q (i : I) := π (R i)
  have failure : ¬MatrixApproximable (fun i j => (M.trace (Q i*Q j)).re) := by
    simpa only [Q, ←map_mul π, preserved] using obs
  obtain ⟨ρ, normalized, cyclic, diag, res⟩ := amplification_restriction M φ
  refine ⟨M, φ, ρ, Q, fac, normalized, cyclic, ?_, diag, fun i => (rp i).map π, failure⟩
  have pair (i j : I) : M.trace (Q i*Q j) = ρ (P i*P j) := by
    change M.trace (φ (Matrix.scalar J (P i))*φ (Matrix.scalar J (P j))) = _
    rw [←map_mul φ, ←map_mul (Matrix.scalar J), Matrix.scalar_apply, res]
  simpa only [pair] using failure

end SynchronousBinary.Six

/-! A spectral obstruction in a diffuse finite factor. Choose the trace on
the amplification before the GNS step, using the bad family on the
constant diagonal. Rescale the two real diagonals by the number of labels.
This places both in the unit ball and only rescales the pencil directions. -/
namespace SynchronousBinary.Six
open scoped ComplexOrder

namespace FactorPencil
variable {J A B : Type} [Fintype J] [DecidableEq J]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Real scalar diagonals in the represented amplification. -/
private def represented (φ : Matrix J J A →⋆ₐ[ℂ] B) : (J → ℝ) →⋆ₐ[ℝ] B :=
  { (φ.toAlgHom.restrictScalars ℝ).comp diagHom with
    map_star' := by
      intro v
      change φ (diagHom (star v)) = star (φ (diagHom v))
      rw [←map_star φ]
      congr 1
      ext i j
      change Matrix.diagonal (fun k => algebraMap ℝ A (star (v k))) i j =
        star (Matrix.diagonal (fun k => algebraMap ℝ A (v k)) j i)
      by_cases h : i = j
      · subst j
        simp [Algebra.algebraMap_eq_smul_one]
      · simp [Matrix.diagonal, h, Ne.symm h] }

omit [DecidableEq J] in
private lemma bounded_diagonal (G : (J → ℝ) →⋆ₐ[ℝ] B) (v : J → ℝ)
    (lo : 0 ≤ v) (hi : v ≤ 1) :
    0 ≤ G v ∧ ‖G v‖ ≤ 1 ∧ (spectrum ℝ (G v)).Finite := by
  have positive (w : J → ℝ) (h : 0 ≤ w) : 0 ≤ G w := by
    let y (j : J) := Real.sqrt (w j)
    have sq : star y * y = w := by
      funext j
      simpa only [Pi.mul_apply, Pi.star_apply, star_trivial] using Real.mul_self_sqrt (h j)
    rw [←sq, map_mul G, map_star G]
    exact star_mul_self_nonneg _
  have pos := positive v lo
  refine ⟨pos, ?_, ?_⟩
  · apply (CStarAlgebra.norm_le_iff_le_algebraMap _ zero_le_one pos).mpr
    rw [map_one]
    have h := positive _ (sub_nonneg.mpr hi)
    rwa [map_sub,map_one,sub_nonneg] at h
  · apply Set.Finite.subset _ (AlgHom.spectrum_apply_subset G.toAlgHom v)
    rw [Pi.spectrum_eq]
    apply Set.finite_iUnion
    intro i
    change (spectrum ℝ (algebraMap ℝ ℝ (v i))).Finite
    rw [spectrum.scalar_eq]
    exact Set.finite_singleton _

omit [PartialOrder A] [StarOrderedRing A] in
private lemma undo_scaling (M : FiniteModel) (φ : Matrix J J A →⋆ₐ[ℂ] M.algebra.toStarSubalgebra)
    (τ : Matrix J J A →ₗ[ℝ] ℝ) (pres : ∀ a, (M.trace (φ a)).re = τ a)
    (a b c : Matrix J J A) (t : ℝ) (nz : t ≠ 0)
    (realized : MatrixPencilRealizable (realPartTrace M.trace.toLinearMap)
      (t⁻¹ • φ a) (t⁻¹ • φ b) (φ c)) :
    MatrixPencilRealizable τ a b c := by
  obtain ⟨d, hd, U, hU, X, Y, Z, hX, hY, hZ, laws⟩ := realized
  refine ⟨d, hd, U, hU, t • X, t • Y, Z, (IsSelfAdjoint.all t).smul hX,
    (IsSelfAdjoint.all t).smul hY, hZ, fun u v s k => ?_⟩
  have eq := laws (u*t) (v*t) s k
  rw [smul_smul, smul_smul, mul_inv_cancel_right₀ nz, mul_inv_cancel_right₀ nz] at eq
  rw [← pres]
  change realPartTrace M.trace.toLinearMap (φ ((u • a + v • b + s • c)^k)) = _
  rw [smul_smul, smul_smul, map_pow φ, map_add φ, map_add φ, ← Complex.coe_smul u,
    ← Complex.coe_smul v, ← Complex.coe_smul s, map_smul, map_smul, map_smul,
    Complex.coe_smul, Complex.coe_smul, Complex.coe_smul]
  exact eq

end FactorPencil
open FactorPencil

/-- In a II₁ factor, there are two positive finite-spectrum contractions
with product zero and a projection whose joint pencil laws cannot occur in
a tracial ultraproduct of matrices. -/
theorem exists_obstructed_factor_pencil :
    ∃ (M : FiniteModel) (a b c : M.algebra.toStarSubalgebra),
      VonNeumannFactor.IsFactor M.algebra ∧ VonNeumannProjection.Diffuse M.algebra ∧
      0 ≤ a ∧ ‖a‖ ≤ 1 ∧ 0 ≤ b ∧ ‖b‖ ≤ 1 ∧ a*b = 0 ∧
      (spectrum ℝ a).Finite ∧ (spectrum ℝ b).Finite ∧ IsStarProjection c ∧
      ¬MatrixPencilRealizable (realPartTrace M.trace.toLinearMap) a b c := by
  classical
  obtain ⟨n, hn, m, ⟨r⟩, hbad⟩ := exists_nonapproximable_finite_normal_family
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let I := Fin n × Bool
  let J := I ⊕ I
  obtain ⟨M, φ, ρ, Q, factor, unit, cyc, bad, pres, proj, obs⟩ :=
    factor_amp (J := J) r.algebra r.trace r.normalized r.cyclic r.projections r.isProjection
      (by simpa only [← r.moments] using hbad)
  have diffuse : VonNeumannProjection.Diffuse M.algebra := by
    by_contra atomic
    exact obs ((matrixApproximable_iff_mem_closure _).mpr (subset_closure
      (matrixRealizable_of_not_diffuse M factor atomic Q proj)))
  let S := binaryProjectionEffects r.projections (Fintype.card (Fin n) : ℝ)⁻¹
  have hp : ∀ i, 0 ≤ S i := binaryProjectionEffects_nonneg r.projections r.isProjection _
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hs := binaryProjectionEffects_sum r.projections
  let c := columnProjection S
  let G := represented φ
  let x := labels J
  let t : ℝ := Fintype.card J
  have ht : 0 < t := Nat.cast_pos.mpr Fintype.card_pos
  have lo (j : J) : 0 ≤ t⁻¹ * x j := by dsimp [x,labels]; positivity
  have hi (j : J) : t⁻¹ * x j ≤ 1 := by
    apply (inv_mul_le_one₀ ht).mpr
    change ((Fintype.equivFin J j).val : ℝ) + 1 ≤ (Fintype.card J : ℝ)
    exact_mod_cast (Fintype.equivFin J j).isLt
  let l := t⁻¹ • leftD x
  let u := t⁻¹ • rightD x
  obtain ⟨lp, ln, lf⟩ := bounded_diagonal G l
    (by intro j; cases j <;> simp [l, leftD, lo])
    (by intro j; cases j <;> simp [l, leftD, hi])
  obtain ⟨up, un, uf⟩ := bounded_diagonal G u
    (by intro j; cases j <;> simp [u, rightD, lo])
    (by intro j; cases j <;> simp [u, rightD, hi])
  have zero : l*u = 0 := by funext j; cases j <;> simp [l, u, leftD, rightD]
  refine ⟨M, G l, G u, φ c, factor, diffuse, lp, ln, up, un, ?_, lf, uf,
    (columnProjection_proj S hp hs).map φ, ?_⟩
  · rw [←map_mul,zero,map_zero]
  · intro realized
    dsimp only [l, u] at realized
    rw [map_smul G, map_smul G] at realized
    have laws := undo_scaling M φ (ampTrace ρ) pres (diagHom (leftD x))
      (diagHom (rightD x)) c t ht.ne' realized
    have fit := column_pencil_forces_approximation ρ unit cyc S hp hs laws
    exact bad (binaryProjectionEffects_approximable_implies ρ unit r.projections r.isProjection fit)

end SynchronousBinary.Six
