import SynchronousBinary.Six.Geometry.SixEdgeWeights
import SynchronousBinary.Six.Analysis.SixTestedFrame

/-! The bounded inverses and the endpoint edge functions on the recovered common
corners. In the second matching the error is `t²/d²`, with d coming from the
first pair and the horizontal transport, not from its own vanishing bias t. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Front
open MatrixAnalysis VonNeumannOrder
open scoped CStarAlgebra ComplexOrder Ring
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {M : VonNeumannAlgebra V} {τ : M.toStarSubalgebra →ₚ[ℂ] ℂ}

lemma partial_norm (v : PartialIsometry M) : ‖v.val‖ ≤ 1 := by
  have le := IsStarProjection.norm_le _ v.initial_projection
  change ‖star v.val*v.val‖ ≤ 1 at le
  rw [CStarRing.norm_star_mul_self] at le
  nlinarith only [le,norm_nonneg v.val]

private theorem matched_edge (p q : M.toStarSubalgebra) (hp : IsStarProjection p) (hq : IsStarProjection q) (δ d : ℝ)
    (d0 : 0<d) (d1 : d<1) (δ0 : 0<δ) (δd : δ≤d) (S : Sides (biased p q δ))
    (lower : d • S.E≤(biased p q δ)⁺) (upper : (biased p q δ)⁺≤S.E) (lowerneg : d • S.F≤(biased p q δ)⁻) :
    let H := biased p q δ; let C := companion p q δ; let W := S.F*C*S.E
    cornerInverse S.E H⁺=H⁻¹ʳ*S.E ∧ cornerInverse S.F H⁻= -(H⁻¹ʳ*S.F) ∧
    CFC.abs W=edge δ (H⁺+(1-S.E)) ∧ ‖CFC.abs W-CFC.sqrt (S.E-(H⁺)^2)‖ ≤ (δ/d)^2 := by
  let H := biased p q δ; let C := companion p q δ
  obtain ⟨unit,sc,_,_,sq,anti,l,r⟩ := pair_relations p q hp hq δ δ0 (δd.trans_lt d1)
  have sh := biased_selfAdjoint p q hp hq δ
  obtain ⟨xi,yi⟩ := sides_inverses S sh unit d0 d1.le lower lowerneg
  have hz : (C-δ • H⁻¹ʳ)*H= -(H*(C-δ • H⁻¹ʳ)) := by
    rw [r,l,difference_anticommute p q hp.isIdempotentElem.eq hq.isIdempotentElem.eq,neg_mul,smul_neg]
  have gram := companion_modulus H C S sh sc unit δ sq anti hz
  rw [←xi] at gram
  exact ⟨xi,yi,corner_edge S.E H⁺ _ S.eproj (CFC.posPart_nonneg _).isSelfAdjoint S.ePos d δ d0 d1.le δ0.le δd lower upper gram⟩

/-- The two companion blocks, actual inverses in the corners and the uniform
limiting edge in the t-pair, all for the exact table being tested. -/
theorem frame_edges (Q : Fin 5 → M.toStarSubalgebra) (hp : ∀ i,IsStarProjection (Q i)) (γ r d t α : ℝ)
    (t0 : 0<t) (td : t<d) (d1 : d<1) (Z : FiveFrame M τ (biased (Q 0) (Q 1) d) (biased (Q 2) (Q 3) t)
      (companion (Q 0) (Q 1) d) (companion (Q 2) (Q 3) t) (Q 4) γ r d t α) :
    let H := biased (Q 0) (Q 1) d; let G := biased (Q 2) (Q 3) t
    let C := companion (Q 0) (Q 1) d; let K := companion (Q 2) (Q 3) t
    let W₀ := Z.F*C*Z.E; let W₁ := Z.F*K*Z.E; let W := Z.m₁.v.val*CFC.sqrt (Z.E-(G⁺)^2)
    Z.E*C*Z.E=d • cornerInverse Z.E H⁺ ∧ Z.F*C*Z.F=(-d) • cornerInverse Z.F H⁻ ∧
    Z.E*K*Z.E=t • cornerInverse Z.E G⁺ ∧ Z.F*K*Z.F=(-t) • cornerInverse Z.F H⁻ ∧
    W₀=Z.m₀.v.val*edge d (H⁺+(1-Z.E)) ∧ W₁=Z.m₁.v.val*edge t (G⁺+(1-Z.E)) ∧ ‖W₁-W‖ ≤ (t/d)^2 := by
  obtain ⟨dlo,dhi,xlo,xhi,ylo,_⟩ := Z.bounds
  have a := matched_edge _ _ (hp 0) (hp 1) d d (t0.trans td) d1 (t0.trans td) le_rfl Z.S
    (Z.e₀ ▸ dlo) (Z.e₀ ▸ dhi) (Z.f₀ ▸ ylo)
  have b := matched_edge _ _ (hp 2) (hp 3) t d (t0.trans td) d1 t0 td.le Z.S'
    (Z.e₁ ▸ xlo) (Z.e₁ ▸ xhi) (by rw [Z.f₁,←Z.commonNeg]; exact ylo)
  dsimp only at a b ⊢
  rw [Z.e₀,Z.f₀] at a; rw [Z.e₁,Z.f₁] at b
  obtain ⟨ei,fi,edge₀,_⟩ := a; obtain ⟨ei',fi',edge₁,bd⟩ := b
  refine ⟨ei ▸ Z.diag₀.1,?_,ei' ▸ Z.diag₁.1,?_,?_,?_,?_⟩
  · rw [fi,neg_smul,smul_neg,neg_neg,Z.diag₀.2]
  · rw [Z.commonNeg,fi',neg_smul,smul_neg,neg_neg,Z.diag₁.2]
  · rw [←edge₀,Z.polar₀]
  · rw [←edge₁,Z.polar₁]
  · rw [←Z.polar₁,←mul_sub]
    exact (norm_mul_le ..).trans (by simpa only [one_mul] using mul_le_mul (partial_norm Z.m₁.v) bd (norm_nonneg _) zero_le_one)

end SynchronousBinary.Six.Front
