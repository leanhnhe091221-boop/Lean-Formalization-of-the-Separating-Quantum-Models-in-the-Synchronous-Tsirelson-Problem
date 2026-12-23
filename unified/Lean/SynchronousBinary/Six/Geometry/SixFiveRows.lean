import SynchronousBinary.Six.Geometry.SixFrontEnergy

/-! Transfer of the common-negative-support certificate from the source to every
faithful realization of the five-row Gram table. The competitor is supplied only
pairwise projection moments; its positive and negative parts are computed there. -/
noncomputable section
namespace SynchronousBinary.Six
open scoped ComplexOrder CStarAlgebra
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- Joint evaluation of one real affine expression on two lists of projections. -/
inductive Paired {I : Type*} (P : I → A) (Q : I → B) : A → B → Prop
  | one : Paired P Q 1 1
  | gen (i : I) : Paired P Q (P i) (Q i)
  | add {a a' b b'} : Paired P Q a a' → Paired P Q b b' → Paired P Q (a+b) (a'+b')
  | sub {a a' b b'} : Paired P Q a a' → Paired P Q b b' → Paired P Q (a-b) (a'-b')
  | smul {a a'} (s : ℝ) : Paired P Q a a' → Paired P Q (s • a) (s • a')

theorem Paired.linear {I : Type*} {P : I → A} {Q : I → B} (τ : A →ₗ[ℝ] ℝ) (σ : B →ₗ[ℝ] ℝ)
    (h : ∀ i, τ (P i) = σ (Q i)) (h1 : τ 1 = σ 1) {a a'} (ha : Paired P Q a a') : τ a = σ a' := by
  induction ha <;> simp_all

theorem Paired.gram {I : Type*} {P : I → A} {Q : I → B} (τ : A →ₗ[ℝ] ℝ) (σ : B →ₗ[ℝ] ℝ)
    (h : ∀ i j, τ (P i*P j) = σ (Q i*Q j)) (hl : ∀ i, τ (P i) = σ (Q i)) (h1 : τ 1 = σ 1)
    {a a' b b'} (ha : Paired P Q a a') (hb : Paired P Q b b') : τ (a*b) = σ (a'*b') := by
  induction ha with
  | one => simpa using hb.linear τ σ hl h1
  | gen i => induction hb <;> simp_all [mul_add, mul_sub]
  | add _ _ ia ib => simp only [add_mul, map_add, ia, ib]
  | sub _ _ ia ib => simp only [sub_mul, map_sub, ia, ib]
  | smul _ _ ih => simp only [smul_mul_assoc, map_smul, ih]

def verticalAffine (γ r : ℝ) (h₀ h₁ b : A) := (γ-1)⁻¹ • (γ • h₀ - h₁ - r • b)

private theorem biased_sa (p q : A) (hp : IsStarProjection p) (hq : IsStarProjection q) (δ : ℝ) :
    IsSelfAdjoint (biased p q δ) := (hp.isSelfAdjoint.sub hq.isSelfAdjoint).add
      ((IsSelfAdjoint.all δ).smul ((hp.isSelfAdjoint.add hq.isSelfAdjoint).sub (IsSelfAdjoint.one _)))

variable [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]

theorem five_rows_common_negative
    (ρ : A →ₚ[ℂ] ℂ) (σ : B →ₚ[ℂ] ℂ) (h1 : ρ 1 = σ 1)
    (hρ : ∀ a b, ρ (a*b) = ρ (b*a)) (hσ : ∀ a b, σ (a*b) = σ (b*a))
    (hf : ∀ a, σ (star a*a) = 0 → a = 0)
    (P : Fin 5 → A) (Q : Fin 5 → B) (hP : ∀ i, IsStarProjection (P i))
    (hQ : ∀ i, IsStarProjection (Q i)) (hm : ∀ i j, ρ (P i*P j) = σ (Q i*Q j))
    (γ r d t : ℝ) (hγ : 1 < γ) (hr : 0 < r)
    (s₀ : (ρ (P 0 + P 1 - 1)).re = 0) (s₁ : (ρ (P 2 + P 3 - 1)).re = 0)
    (sourceCommon : (biased (P 0) (P 1) d)⁻ = (biased (P 2) (P 3) t)⁻)
    (sourceAffine : verticalAffine γ r (biased (P 0) (P 1) d) (biased (P 2) (P 3) t) (P 4) =
      -(biased (P 0) (P 1) d)⁻) :
    let H₀ := biased (Q 0) (Q 1) d
    let H₁ := biased (Q 2) (Q 3) t
    H₀⁻ = H₁⁻ ∧ verticalAffine γ r H₀ H₁ (Q 4) = -H₀⁻ ∧ Q 4*H₀⁻ = 0 ∧
      H₁⁺ = γ • H₀⁺ - r • Q 4 := by
  let μ := realPartTrace ρ.toLinearMap
  let ν := realPartTrace σ.toLinearMap
  have m (i j) : μ (P i*P j) = ν (Q i*Q j) := congrArg Complex.re (hm i j)
  have l (i) : μ (P i) = ν (Q i) := by simpa only [(hP i).isIdempotentElem.eq, (hQ i).isIdempotentElem.eq] using m i i
  have unit : μ 1 = ν 1 := congrArg Complex.re h1
  have bp (i j : Fin 5) (δ : ℝ) : Paired P Q (biased (P i) (P j) δ) (biased (Q i) (Q j) δ) :=
    ((Paired.gen i).sub (.gen j)).add (.smul δ (((Paired.gen i).add (.gen j)).sub .one))
  let U := verticalAffine γ r (biased (P 0) (P 1) d) (biased (P 2) (P 3) t) (P 4)
  let V := verticalAffine γ r (biased (Q 0) (Q 1) d) (biased (Q 2) (Q 3) t) (Q 4)
  have vu : Paired P Q U V := .smul _ (((Paired.smul γ (bp 0 1 d)).sub (bp 2 3 t)).sub (.smul r (.gen 4)))
  have energies (i j : Fin 5) (δ : ℝ) (s : μ (P i+P j-1) = 0)
      (negU : U = -(biased (P i) (P j) δ)⁻) :
      (σ ((biased (Q i) (Q j) δ)⁻*(biased (Q i) (Q j) δ)⁻)).re = (σ (V*V)).re := by
    have ss := (Paired.sub ((Paired.gen i).add (.gen j)) .one).linear μ ν l unit
    have su := biased_negative_square (τ := μ) (fun a b => congrArg Complex.re (hρ a b))
      (Complex.continuous_re.comp (map_continuous ρ)) _ _ (hP i) (hP j) δ s
    have sv := biased_negative_square (τ := ν) (fun a b => congrArg Complex.re (hσ a b))
      (Complex.continuous_re.comp (map_continuous σ)) _ _ (hQ i) (hQ j) δ (ss ▸ s)
    have be := (bp i j δ).gram μ ν m l unit (bp i j δ)
    have dif := (Paired.sub (Paired.gen i) (.gen j)).linear μ ν l unit
    have uu := vu.gram μ ν m l unit vu
    change ν (_*_) = ν (V*V)
    dsimp only at su sv
    rw [sv, ← be, ← dif, ← su, ← uu, negU, neg_mul_neg]
  let H₀ := biased (Q 0) (Q 1) d
  let H₁ := biased (Q 2) (Q 3) t
  have sa₀ := biased_sa _ _ (hQ 0) (hQ 1) d
  have sa₁ := biased_sa _ _ (hQ 2) (hQ 3) t
  have saV : IsSelfAdjoint V := (IsSelfAdjoint.all ((γ-1)⁻¹)).smul
    ((((IsSelfAdjoint.all γ).smul sa₀).sub sa₁).sub ((IsSelfAdjoint.all r).smul (hQ 4).isSelfAdjoint))
  apply front_common_negative σ hσ hf H₀ H₁ (Q 4) V sa₀ sa₁ (hQ 4) saV γ r hγ hr
  · change (γ-1) • ((γ-1)⁻¹ • _) = _
    rw [smul_smul, mul_inv_cancel₀ (sub_pos.mpr hγ).ne', one_smul]
  · exact energies 0 1 d s₀ sourceAffine
  · exact energies 2 3 t s₁ (sourceAffine.trans (congrArg Neg.neg sourceCommon))

end SynchronousBinary.Six
