import SynchronousBinary.Six.Analysis.SixBiasedPair
import SynchronousBinary.Eight.Clocks.ClockCommonNegativePart

/-! Common vertical space of the two biased pairs, for the general expansion
factor γ > 1 in the six-question manuscript. All three quadratic norms in
the cancellation argument are taken with the *same* target trace. -/
noncomputable section
namespace SynchronousBinary.Six
open scoped ComplexOrder CStarAlgebra
open ProjectionDifference
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The horizontal affine recursion makes the negative parts coincide; it also
puts the digit projection off the entire negative support. -/
theorem front_common_negative (ρ : A →ₚ[ℂ] ℂ) (hρ : ∀ a b, ρ (a*b)=ρ (b*a))
    (hf : ∀ a, ρ (star a*a) = 0 → a = 0)
    (H₀ H₁ B U : A) (h₀ : IsSelfAdjoint H₀) (h₁ : IsSelfAdjoint H₁)
    (hB : IsStarProjection B) (hU : IsSelfAdjoint U) (γ r : ℝ) (hγ : 1 < γ) (hr : 0 < r)
    (aff : (γ-1) • U = γ • H₀ - H₁ - r • B)
    (en₀ : (ρ (H₀⁻*H₀⁻)).re = (ρ (U*U)).re) (en₁ : (ρ (H₁⁻*H₁⁻)).re = (ρ (U*U)).re) :
    H₀⁻ = H₁⁻ ∧ U = -H₀⁻ ∧ B*H₀⁻ = 0 ∧ H₁⁺ = γ • H₀⁺ - r • B := by
  let τ := realPartTrace ρ.toLinearMap
  let N := H₀⁻
  let M := H₁⁻
  let W := H₁⁺ + r • B
  have saN : IsSelfAdjoint N := (CFC.negPart_nonneg H₀).isSelfAdjoint
  have saM : IsSelfAdjoint M := (CFC.negPart_nonneg H₁).isSelfAdjoint
  have eN : τ (N*N) = τ (U*U) := en₀
  have eM : τ (M*M) = τ (U*U) := en₁
  have tr (a b : A) : τ (a*b) = τ (b*a) := congrArg Complex.re (hρ a b)
  have pos (a : A) : 0 ≤ τ (star a*a) := (Complex.nonneg_iff.mp (ρ.map_nonneg (star_mul_self_nonneg a))).1
  have posP (a b : A) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ τ (a*b) :=
    (Complex.nonneg_iff.mp (trace_positive_product ρ hρ a b ha hb)).1
  have Wpos : 0 ≤ W := add_nonneg (CFC.posPart_nonneg H₁) (smul_nonneg hr.le hB.nonneg)
  have huN : (γ-1) • (U*N) = -γ • (N*N) + M*N - W*N := by
    rw [← smul_mul_assoc, aff]
    conv_lhs => rw [← CFC.posPart_sub_negPart H₀ h₀, ← CFC.posPart_sub_negPart H₁ h₁]
    change (γ • (H₀⁺ - N) - (H₁⁺ - M) - r • B)*N = _
    simp only [W, sub_mul, add_mul, smul_mul_assoc, show H₀⁺*N = 0 from CFC.posPart_mul_negPart _, zero_sub]
    module
  have hlin := congrArg τ huN
  simp only [map_smul, smul_eq_mul, map_sub, map_add] at hlin
  have identity : (γ-1)*τ (star (U+N)*(U+N)) + τ (star (M-N)*(M-N)) + 2*τ (W*N) = 0 := by
    simp only [star_add, star_sub, hU.star_eq, saN.star_eq, saM.star_eq, add_mul, mul_add,
      sub_mul, mul_sub, map_add, map_sub, tr N U, tr N M, eN, eM] at hlin ⊢
    linarith only [hlin]
  have hN0 := pos (U+N)
  have hM0 := pos (M-N)
  have hW0 := posP W N Wpos (CFC.negPart_nonneg H₀)
  have hγ' : 0 < γ-1 := by linarith
  have products := mul_nonneg hγ'.le hN0
  have hn : τ (star (U+N)*(U+N)) = 0 := by
    have : (γ-1)*τ (star (U+N)*(U+N)) = 0 := by linarith only [identity, hM0, hW0, products]
    exact (mul_eq_zero.mp this).resolve_left hγ'.ne'
  have hzn := faithful_of_real_square_zero ρ hf (U+N) hn
  have hzm := faithful_of_real_square_zero ρ hf (M-N) (by change τ (star (M-N)*(M-N)) = 0; rw [hn] at identity; linarith)
  have hNM : N = M := (sub_eq_zero.mp hzm).symm
  have hUN : U = -N := eq_neg_of_add_eq_zero_left hzn
  have hWN : τ (W*N) = 0 := by rw [hn, hzm] at identity; simpa using (by simpa using identity : (2:ℝ)*τ (W*N) = 0)
  have eB : τ (B*N) = 0 := by
    change τ ((H₁⁺+r • B)*N) = 0 at hWN
    rw [add_mul, smul_mul_assoc, map_add, map_smul, smul_eq_mul] at hWN
    have h₁N := posP H₁⁺ N (CFC.posPart_nonneg _) (CFC.negPart_nonneg _)
    have hBN := posP B N hB.nonneg (CFC.negPart_nonneg _)
    by_contra! ne
    have hpos := mul_pos hr (lt_of_le_of_ne hBN (Ne.symm ne))
    linarith
  have hBN : B*N = 0 := by
    let V := CFC.sqrt N
    have sv : star V = V := (CFC.sqrt_nonneg N).isSelfAdjoint.star_eq
    have vv : V*V = N := CFC.sqrt_mul_sqrt_self _ (CFC.negPart_nonneg _)
    have zero := faithful_of_real_square_zero ρ hf (B*V) (by
      change τ (star (B*V)*(B*V)) = 0
      rw [star_mul, sv, hB.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc B B, hB.isIdempotentElem.eq,
        tr V, mul_assoc, vv, eB])
    rw [← vv, ← mul_assoc, zero, zero_mul]
  refine ⟨hNM, hUN, hBN, ?_⟩
  rw [hUN, ← CFC.posPart_sub_negPart H₀ h₀, ← CFC.posPart_sub_negPart H₁ h₁] at aff
  change (γ-1) • (-N) = γ • (H₀⁺-N) - (H₁⁺-M) - r • B at aff
  rw [← hNM] at aff
  apply sub_eq_zero.mp
  calc H₁⁺ - (γ • H₀⁺ - r • B) = (γ-1) • (-N) - (γ • (H₀⁺-N) - (H₁⁺-N) - r • B) := by module
       _ = 0 := sub_eq_zero.mpr aff

end SynchronousBinary.Six
