import SynchronousBinary.Tsirelson.EmbeddingThreshold
import SynchronousBinary.Tsirelson.EmbeddingUniform

/-! Lifting spectral comparisons to unrestricted tracial inputs.
The threshold cost is the real trace of one fixed element including
the positive parts. An extreme minimizing trace preserves this formula. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Threshold
open Band Filter Topology
open scoped ComplexOrder CStarAlgebra
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {n : ℕ} (C : Moments (Fin 4)) (b : Fin 4 → ℝ) (a : ℝ) (y : Fin n → ℝ)

def thresholdElement (P : Fin 4 → A) : A :=
  (∑ j, ∑ i ∈ Finset.Iio j, (C i j : ℂ) • (P i * P j)) +
    (∑ i, (b i : ℂ) • P i) + (-a:ℂ) • ∑ k, ((∑ i, P i) - y k • (1:A))⁺

omit [StarOrderedRing A] in
theorem threshold_eval (P : Fin 4 → A) (τ : A →ₚ[ℂ] ℂ) :
    (τ (thresholdElement C b a y P)).re = thresholdScore τ C b a y P := by
  simp only [thresholdElement,thresholdScore,baseScore,penalty,map_add,map_sum,map_smul,
    smul_eq_mul,Complex.add_re,Complex.re_sum,Complex.re_ofReal_mul,neg_mul,Complex.neg_re]

omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in
theorem thresholdElement_map (P : Fin 4 → A) (hp : ∀ i, IsStarProjection (P i))
    (π : A →⋆ₐ[ℂ] B) :
    thresholdElement C b a y (fun i => π (P i)) = π (thresholdElement C b a y P) := by
  have hs : IsSelfAdjoint (∑ i, P i) := by
    simp only [IsSelfAdjoint,star_sum,fun i => (hp i).isSelfAdjoint.star_eq]
  have h (k : Fin n) :
      ((∑ i, π (P i)) - y k • (1:B))⁺ = π (((∑ i, P i) - y k • (1:A))⁺) := by
    rw [← map_sum,shifted_positive_eq _ (hs.map π),shifted_positive_eq _ hs,
      π.map_cfc _ _ (by fun_prop) (map_continuous _) hs (hs.map π)]
  simp only [thresholdElement,h,map_add,map_smul,map_sum,map_mul]

end

theorem SpectralTransferFive.of_ready {n : ℕ} {C : Moments (Fin 4)} {b : Fin 4 → ℝ}
    {a : ℝ} {y : Fin n → ℝ} (h : SpectralTransferFive n C b a y) (h5 : ∀ X : Restricted.Space.{0},
      Five.Normal X → VonNeumannFactor.IsFactor X.M → Five.Ready X) :
    SpectralTransfer n C b a y := by
  rintro ⟨X,r⟩
  let x := thresholdElement C b a y r.projections
  let L : (r.algebra.toStarSubalgebra → ℂ) →L[ℝ] ℝ :=
    { toFun := fun f => (f x).re
      map_add' := fun _ _ => rfl
      map_smul' := fun a f => by
        simp only [Pi.smul_apply,← Complex.coe_smul,smul_eq_mul,Complex.re_ofReal_mul]
        rfl
      cont := Complex.continuous_re.comp (continuous_apply _) }
  obtain ⟨Z,s,π,hf,hp,hle⟩ := Restricted.factor_minimum r L
  obtain ⟨w,hw,he⟩ := h ⟨Z,s⟩ hf
    (h5 (Five.space s) ⟨s.faithful,s.normal⟩ hf)
  refine ⟨w,hw,he.trans ?_⟩
  change thresholdScore s.trace C b a y s.projections ≤
      thresholdScore r.trace C b a y r.projections
  rw [← threshold_eval,← threshold_eval,funext hp,
    thresholdElement_map C b a y _ r.isProjection π]
  exact hle

theorem SpectralTransferFive.general {n : ℕ} {C : Moments (Fin 4)} {b : Fin 4 → ℝ}
    {a : ℝ} {y : Fin n → ℝ} (h : SpectralTransferFive n C b a y) (h5 : E 5) :
    SpectralTransfer n C b a y :=
  h.of_ready fun X hn _ =>
    .inl (h5.amplificationTest X.M X.tr X.one X.cyc hn.1 hn.2)

theorem uniform_of_five (phys : Physical.PhysicalInputFive) (h5 : E 5)
    (α : ℝ) {r : Fin 4 → ℝ} (hp : ∀ i, 0 < r i) (hr : r 0 ≠ r 1) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {κ β U : ℝ}, 0 < κ → 0 ≤ β → β ≤ 1/32 → 2 ≤ U →
    ∀ μ : ℝ, (∀ i j, AnalyticAt ℝ (fun δ => coeff α r κ β (scale r ε) δ i j) 0) ∧
      ∀ᶠ δ in 𝓝[>] (0:ℝ),
        SpectralTransfer ⌊(U+6)/δ⌋₊ (coeff α r κ β (scale r ε) δ)
          (fun _ => κ*δ*(curve U μ β 0 - 1)) (κ*δ) (fun k => curve U μ β ((k.val+1:ℝ)*δ)) := by
  filter_upwards [uniform_five phys α hp hr] with ε h
  intro κ β U hk hb hb' hu μ
  obtain ⟨ha,ht⟩ := h hk hb hb' hu μ
  exact ⟨ha,ht.mono fun _ h => h.general h5⟩

end SynchronousBinary.Tsirelson.Threshold
