import SynchronousBinary.Four.Exact.FrameEquations

/-!
# A rational polynomial cutting out the exceptional locus of (4.8)

This gives a second, coordinate proof of the algebraic-independence
remark. It uses the rational frames and the square system of
`FrameEquations`, independently of the translation argument.
-/
noncomputable section
namespace SynchronousBinary.FourExact
open Module LinearMap FourGraded MvPolynomial

namespace RationalTest

private def RationalScalar (z : ℂ) : Prop := (fun _ : Coefficients => z) ∈ polynomials

private lemma RationalScalar.mul {x y : ℂ} (hx : RationalScalar x) (hy : RationalScalar y) :
    RationalScalar (x*y) := polynomials.mul_mem hx hy

private lemma RationalScalar.sum {ι : Type} [Fintype ι] {x : ι → ℂ}
    (h : ∀ i, RationalScalar (x i)) : RationalScalar (∑ i, x i) :=
  sum_mem (f := fun i _ => x i) h

variable {d : ℕ} {U : System (Fin d → ℂ)} {r : Fin 4 → ℕ}
    (b : ∀ i, Basis (Fin (r i)) ℂ (U i)) (t : Equiv.Perm (Fin 4))

lemma exists_rational_determinant
    (hb : ∀ i m l, ∃ a c : ℚ, (b i m).val l = (a : ℂ) + (c : ℂ) * Complex.I) :
    ∃ p : PolynomialQ, ∀ a, aeval a p = ‖LinearMap.det (equations b t (complexWeights a))‖^2 := by
  classical
  have hB (i m l) : RationalScalar ((b i m).val l) := by
    obtain ⟨a,c,he⟩ := hb i m l
    rw [he]
    exact gaussian a c
  have hcol (i) (x : Fin (r i) → ℂ) (hx : ∀ j, RationalScalar (x j)) (l) :
      RationalScalar (columns b i x l) := by
    rw [columns_apply]
    exact RationalScalar.sum fun j => (hx j).mul (hB _ _ _)
  apply determinant_normSq (fun a => equations b t (complexWeights a))
  intro i j
  let f : Variables d r t → ℂ := Pi.single j 1
  have hf (z) : RationalScalar (f z) := by
    rw [show f z = _ from Pi.single_apply j (1 : ℂ) z]
    split
    · exact polynomials.one_mem
    · exact polynomials.zero_mem
  have hrow (u k m n) : RationalScalar (rows t f u (b k m) n) := by
    rw [rows_apply]
    exact RationalScalar.sum fun l => (hf _).mul (hB _ _ _)
  rcases i with ⟨k,m,l⟩ | ⟨k,m,n⟩
  · change (fun a => (weighted (complexWeights a) (imageMaps b t f) (t k) (b k m)) l -
      columns b (t k) (auxiliary t f k m) l) ∈ polynomials
    have h₁ : (fun a => (weighted (complexWeights a) (imageMaps b t f) (t k) (b k m)) l) ∈
        polynomials := by
      simp only [weighted_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact sum_mem (f := fun u a => sixWeights (complexWeights a) (t k) u *
        imageMaps b t f u (b k m) l) fun u =>
          polynomials.mul_mem (weight (t k) u) (hcol u _ (hrow u k m) l)
    exact polynomials.sub_mem h₁ (hcol _ _ (fun _ => hf _) l)
  · exact hrow (t k) k m n

end RationalTest

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

lemma good_equiv {U : System V} {Z : System W} (e : V ≃ₗ[ℂ] W)
    (he : ∀ i, (U i).map e.toLinearMap = Z i)
    (σ : Equiv.Perm (Fin 4)) (c : Fin 6 → ℂ) :
    Good c U (U ∘ σ) ↔ Good c Z (Z ∘ σ) :=
  ⟨Good.of_equiv e.symm (fun i => (Submodule.map_symm_eq_iff e).mpr (he i)),
    Good.of_equiv e he⟩

/-- For each relabeling the exceptional set in ℝ⁶ is the zero set of a
nonzero polynomial over ℚ. The polynomial comes from a determinant norm
square in rational coordinates. -/
theorem Stable.rational_exceptional [FiniteDimensional ℂ V] {U : System V}
    (hu : Stable U) (hs : slope U < 2) (σ : Equiv.Perm (Fin 4)) :
    ∃ p : MvPolynomial (Fin 6) ℚ, p ≠ 0 ∧
      ∀ a : Fin 6 → ℝ, Good (complexWeights a) U (U ∘ σ) ↔ aeval a p ≠ 0 := by
  let d := finrank ℂ V
  let e : V ≃ₗ[ℂ] (Fin d → ℂ) := (Module.finBasis ℂ V).equivFun
  let Z := imageSystem U e.toLinearMap
  have he (i) : (U i).map e.toLinearMap = Z i := rfl
  have hz := hu.of_equiv e he
  have hsz : slope Z < 2 := by
    have hmass : mass Z = mass U :=
      Finset.sum_congr rfl (fun i _ => dimC_map_inj e.injective (U i))
    rwa [slope,hmass,dimC,← e.finrank_eq]
  obtain ⟨f,hf⟩ := hz.gaussian_rational_bases hsz
  let X := imageSystem Z f.toLinearMap
  have hef (i) : (Z i).map f.toLinearMap = X i := rfl
  choose b hb using hf
  obtain ⟨p,hp⟩ := RationalTest.exists_rational_determinant (U := X) b σ.symm hb
  have hiff (a : Fin 6 → ℝ) :
      Good (complexWeights a) U (U ∘ σ) ↔ aeval a p ≠ 0 := by
    rw [good_equiv e he σ,good_equiv f hef σ,hp]
    have h := RationalTest.good_iff_det_ne_zero (U := X) b σ.symm (complexWeights a)
    simpa only [Equiv.symm_symm, ne_eq, sq_eq_zero_iff, norm_eq_zero] using h
  refine ⟨p,?_,hiff⟩
  have h1 : complexWeights 1 = 1 := by ext j; simp [complexWeights]
  have hne := (hiff 1).mp (by rw [h1]; exact hu.good_one hs σ)
  exact fun h => hne (by rw [h,map_zero])

/-- The coordinate proof of the algebraic independence criterion. -/
theorem Stable.good_of_rational_test [FiniteDimensional ℂ V] {U : System V}
    (hu : Stable U) (hs : slope U < 2) (σ : Equiv.Perm (Fin 4))
    {a : Fin 6 → ℝ} (ha : AlgebraicIndependent ℚ a) :
    Good (complexWeights a) U (U ∘ σ) := by
  obtain ⟨p,hp,h⟩ := hu.rational_exceptional hs σ
  exact (h a).mpr fun hz => hp (algebraicIndependent_iff.mp ha p hz)

end SynchronousBinary.FourExact
