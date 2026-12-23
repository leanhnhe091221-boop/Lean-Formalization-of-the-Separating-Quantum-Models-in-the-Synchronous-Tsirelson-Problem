import SynchronousBinary.Six.Analysis.SixPOVMColumn
import SynchronousBinary.Matrix.Ultraproducts.MatrixUltraproductCornerPOVM

/-! The reconstruction lemma of the six-measurement manuscript, in moment form.
The target is not assumed to come with spectral projections, with the source
coordinates, or with any of the matrix units used to encode the source. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six
open MatrixAnalysis Filter
open scoped ComplexOrder
variable {I A B : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

def labels (J : Type*) [Fintype J] (j : J) : ℝ := ((Fintype.equivFin J j).val : ℝ) + 1

private theorem labels_injective (J : Type*) [Fintype J] : Function.Injective (labels J) := by
  intro i j h
  apply (Fintype.equivFin J).injective
  apply Fin.ext
  exact_mod_cast add_right_cancel (show ((Fintype.equivFin J i).val : ℝ)+1 = _ from h)

private theorem labels_pos (J : Type*) [Fintype J] (j : J) : 0 < labels J j := by
  unfold labels
  positivity

private theorem faithful_real_squares (σ : B →ₚ[ℂ] ℂ) (hf : ∀ a, σ (star a*a) = 0 → a = 0) :
    FaithfulSquares (realPartTrace σ.toLinearMap) := by
  intro x hx hz
  apply hf
  apply Complex.ext
  · simpa only [hx.star_eq, ← sq, Complex.zero_re] using (show (σ (x^2)).re = 0 from hz)
  · exact (Complex.nonneg_iff.mp (σ.map_nonneg (star_mul_self_nonneg x))).2.symm

/-- The two spectra and the range projection encode the original POVM in the
normalized corner. Input is only equality of scalar moments of every direction. -/
theorem reconstruct_povm_from_pencil
    (ρ : A →ₚ[ℂ] ℂ) (hρ : ρ 1 = 1) (htr : ∀ a b, ρ (a*b) = ρ (b*a))
    (S : I → A) (hp : ∀ i, 0 ≤ S i) (hs : ∑ i, S i = 1)
    (σ : B →ₚ[ℂ] ℂ) (hσ : ∀ a b, σ (a*b) = σ (b*a)) (hf : ∀ a, σ (star a*a) = 0 → a = 0)
    (a b c : B) (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) (hc : IsSelfAdjoint c)
    (h : PencilLaws (ampTrace ρ) (realPartTrace σ.toLinearMap)
      (diagHom (leftD (labels (I ⊕ I)))) (diagHom (rightD (labels (I ⊕ I)))) (columnProjection S)
      a b c) :
    IsStarProjection c ∧ c ≠ 0 ∧ ∃ T : I → B, (∀ i, 0 ≤ T i) ∧ (∑ i, T i) = c ∧
      (∀ i, c*T i*c = T i) ∧ ∀ i j, (σ (T i*T j)).re / (σ c).re = (ρ (S i*S j)).re := by
  classical
  let x := labels (I ⊕ I)
  let F := diagHom (J := I ⊕ I) (A := A)
  let C := columnProjection S
  let τ := realPartTrace σ.toLinearMap
  have hτ (v w : B) : τ (v*w) = τ (w*v) := congrArg Complex.re (hσ v w)
  have hfaith : FaithfulSquares τ := faithful_real_squares σ hf
  have hC := columnProjection_proj S hp hs
  have hcm : SameMoments (ampTrace ρ) τ C c := by simpa using h 0 0 1
  have c2 : c*c = c := by
    have rel := hcm.transfer_relation hc hfaith (p := Polynomial.X^2) (q := Polynomial.X)
    simpa only [map_pow, Polynomial.aeval_X, map_mul, sq] using rel (by simpa only [map_pow,
      Polynomial.aeval_X, map_mul, sq] using hC.isIdempotentElem.eq)
  have mass : τ c = (Fintype.card (I ⊕ I) : ℝ)⁻¹ :=
    (by simpa only [pow_one] using (hcm 1).symm : τ c = ampTrace ρ C) |>.trans
      (columnProjection_mass ρ hρ S hp hs)
  have hm : 0 < τ c := by rw [mass]; positivity
  refine ⟨⟨c2, hc⟩, fun he => hm.ne' (by rw [he, map_zero]), ?_⟩
  obtain ⟨G, hGa, hGb, hG, _⟩ := copy_pencil_diagonal F (leftD x) (rightD x)
    (by simpa only [leftD_add_rightD] using labels_injective (I ⊕ I)) C a b c ha hb
    (ampTrace ρ) τ (ampTrace_cyclic ρ htr) hτ hfaith h
  let U (k : I ⊕ I) := c*G (atom k)*c
  have gproj (k : I ⊕ I) : IsStarProjection (G (atom k)) :=
    ⟨by rw [IsIdempotentElem, ← map_mul, atom_sq], hG _⟩
  have hU (k : I ⊕ I) : 0 ≤ U k := by
    simpa only [U, hc.star_eq] using star_left_conjugate_nonneg (gproj k).nonneg c
  have sumU : (∑ k, U k) = c := by
    simp only [U, ← Finset.sum_mul, ← Finset.mul_sum, ← map_sum, atoms_sum, map_one, mul_one, c2]
  have cornerU (k : I ⊕ I) : c * U k * c = U k := by
    dsimp [U]
    calc _ = (c*c)*G (atom k)*(c*c) := by simp only [mul_assoc]
         _ = _ := by rw [c2]
  let w (i j : I) := τ c * ((ρ (S i * S j)).re / 4)
  have pairMatch (i j : I) :
      τ (U (.inl i)*U (.inl i)) = w i i ∧ τ (U (.inr j)*U (.inr j)) = w j j ∧
      τ (U (.inl i)*U (.inr j)) = w i j := by
    have H := recover_two_atoms F G x (labels_injective _) (fun k => (labels_pos _ k).ne')
      (ampTrace_cyclic ρ htr) hτ (c := C) (c' := c) (by simpa only [hGa, hGb] using h) i j
    have key (k l : I ⊕ I) : blockPair (ampTrace ρ) C (F (atom k)) (F (atom l)) =
        w (untag k) (untag l) := by
      simpa only [w, mass] using columnProjection_pair ρ htr S hp hs k l
    dsimp only at H
    simp only [U, corner_pair τ hτ _ _ _ c2]
    exact ⟨H.1.symm.trans (key _ _), H.2.1.symm.trans (key _ _), H.2.2.symm.trans (key _ _)⟩
  have same (i : I) : U (.inl i) = U (.inr i) := by
    have HH := pairMatch i i
    apply sub_eq_zero.mp
    apply hfaith _ ((hU _).isSelfAdjoint.sub (hU _).isSelfAdjoint)
    rw [sq, sub_mul, mul_sub, mul_sub, map_sub, map_sub, map_sub, hτ (U (.inr i)) (U (.inl i)),
      HH.1, HH.2.1, HH.2.2]
    ring
  refine ⟨fun i => U (.inl i) + U (.inr i), fun i => add_nonneg (hU _) (hU _), ?_, ?_, ?_⟩
  · simpa only [Fintype.sum_sum_type, Finset.sum_add_distrib] using sumU
  · intro i
    rw [mul_add, add_mul, cornerU, cornerU]
  · intro i j
    change τ ((U (.inl i) + U (.inr i)) * (U (.inl j) + U (.inr j))) / τ c = _
    rw [← same i, same j, add_mul, mul_add, map_add, map_add, (pairMatch i j).2.2]
    dsimp only [w]
    field_simp [hm.ne']
    ring

end SynchronousBinary.Six
