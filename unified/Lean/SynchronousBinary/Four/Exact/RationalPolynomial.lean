import SynchronousBinary.Four.Exact.RationalFrames

/-!
# Polynomial tests over ℚ(i)

For real inputs, the real and imaginary parts of a polynomial with
Gaussian rational coefficients are polynomials over ℚ. We record this
as a subring of complex-valued functions on the six real coordinates.
-/
noncomputable section
namespace SynchronousBinary.FourExact.RationalTest
open Module LinearMap MvPolynomial FourGraded

abbrev Coefficients := Fin 6 → ℝ
abbrev PolynomialQ := MvPolynomial (Fin 6) ℚ

def polynomials : Subring (Coefficients → ℂ) where
  carrier := {f | ∃ p q : PolynomialQ, ∀ a, (f a).re = aeval a p ∧ (f a).im = aeval a q}
  zero_mem' := ⟨0,0,by simp⟩
  one_mem' := ⟨1,0,by simp⟩
  add_mem' := by
    rintro f g ⟨p,q,h⟩ ⟨r,s,k⟩
    exact ⟨p+r,q+s,fun a => by simp [h a,k a]⟩
  neg_mem' := by
    rintro f ⟨p,q,h⟩
    exact ⟨-p,-q,fun a => by simp [h a]⟩
  mul_mem' := by
    rintro f g ⟨p,q,h⟩ ⟨r,s,k⟩
    exact ⟨p*r-q*s,p*s+q*r,fun a => by simp [h a,k a]⟩

lemma gaussian (r s : ℚ) : (fun _ : Coefficients => (r : ℂ) + (s : ℂ) * Complex.I) ∈
    polynomials := by
  refine ⟨C r,C s,fun a => ?_⟩
  simp

lemma weight (i j : Fin 4) :
    (fun a => sixWeights (complexWeights a) i j) ∈ polynomials := by
  refine ⟨sixWeights (X : Fin 6 → PolynomialQ) i j,0,fun a => ?_⟩
  simp only [complexWeights_apply]
  fin_cases i <;> fin_cases j <;> simp [sixWeights]

lemma sum_mem {ι : Type*} [Fintype ι] {f : ι → Coefficients → ℂ}
    (h : ∀ i, f i ∈ polynomials) :
    (fun a => ∑ i, f i a) ∈ polynomials := by
  simp_rw [← Finset.sum_apply]
  exact polynomials.sum_mem (fun i _ => h i)

lemma determinant_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Coefficients → Matrix ι ι ℂ}
    (h : ∀ i j, (fun a => M a i j) ∈ polynomials) :
    (fun a => (M a).det) ∈ polynomials := by
  let T : Matrix ι ι polynomials := fun i j => ⟨_,h i j⟩
  have he : (fun a => (M a).det) = T.det.val := by
    funext a
    let e := (Pi.evalRingHom (fun _ : Coefficients => ℂ) a).comp polynomials.subtype
    change (M a).det = e T.det
    rw [RingHom.map_det]
    rfl
  rw [he]
  exact T.det.property

/-- A polynomial over ℚ representing the squared modulus of the determinant. -/
lemma determinant_normSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Coefficients → End ℂ (ι → ℂ))
    (h : ∀ i j, (fun a => T a (Pi.single j 1) i) ∈ polynomials) :
    ∃ p : PolynomialQ, ∀ a, aeval a p = ‖LinearMap.det (T a)‖^2 := by
  have he : ∀ i j, (fun a => LinearMap.toMatrix' (T a) i j) ∈ polynomials := by
    simpa only [LinearMap.toMatrix'_apply] using h
  obtain ⟨p,q,hpq⟩ := determinant_mem (M := fun a => LinearMap.toMatrix' (T a)) he
  refine ⟨p*p+q*q,fun a => ?_⟩
  have hh := hpq a
  simp only [LinearMap.det_toMatrix'] at hh
  rw [Complex.sq_norm,Complex.normSq_apply,hh.1,hh.2,map_add,map_mul,map_mul]

end SynchronousBinary.FourExact.RationalTest
