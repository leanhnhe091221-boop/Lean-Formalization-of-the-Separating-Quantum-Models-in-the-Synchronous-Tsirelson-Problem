import SynchronousBinary.Six.Analysis.SixMatchedSource
import SynchronousBinary.Shared.Traces.TracialUnitaryInvariance

/-! The five rows as actual projections in a finite tracial von Neumann model.
The common vertical operator, the affine recursion, and the mass of the single
unpaired site are verified in the normalized trace of the same amplification. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
noncomputable section
namespace SynchronousBinary.Six.Front
open Matrix
open scoped ComplexOrder CStarAlgebra
variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Coeff (M : FiniteModel) := M.algebra.toStarSubalgebra

def companion {A : Type*} [Ring A] [Algebra ℝ A] (p q : A) (d : ℝ) := (p+q-1)+d • (p-q)

theorem image_diagonal_pos {J A V : Type*} [Fintype J] [DecidableEq J] [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra V] [PartialOrder V] [StarOrderedRing V]
    (φ : Matrix J J A →⋆ₐ[ℂ] V) (z : J → A) (hz : ∀ i,0 ≤ z i) : 0 ≤ φ (diagonal z) := by
  let R := diagonal fun j => CFC.sqrt (z j)
  have sr : star R = R := by rw [Matrix.star_eq_conjTranspose,show R=_ from rfl,diagonal_conjTranspose]; congr 1; funext j; exact (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have sq : R*R=diagonal z := by rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; exact CFC.sqrt_mul_sqrt_self _ (hz i)
  exact (show star (φ R)*φ R=φ (diagonal z) by rw [← map_star,sr,← map_mul,sq]) ▸ star_mul_self_nonneg _

theorem horizontal_projection {A : Type*} [Ring A] [StarRing A] (bit : Option I → A) (h : ∀ i,IsStarProjection (bit i)) :
    IsStarProjection (horizontal bit) := by
  constructor
  · rw [IsIdempotentElem,horizontal,diagonal_mul_diagonal]; congr 1; funext i; cases i with | inl j => exact (h j).isIdempotentElem.eq | inr j => exact zero_mul _
  · change (diagonal _)ᴴ=diagonal _; rw [diagonal_conjTranspose]; congr 1; funext i; cases i with | inl j => exact (h j).isSelfAdjoint.star_eq | inr j => exact star_zero _

private theorem disjoint {A : Type*} [Ring A] (x : Option I → A) (y : I → A) : horizontal x * vertical y = 0 := by
  rw [horizontal,vertical,diagonal_mul_diagonal,← diagonal_zero]; congr 1; funext i; cases i <;> simp

private theorem biased_marginals {A : Type*} [CStarAlgebra A] (τ : A →ₗ[ℝ] ℝ) (p q : A) (δ α : ℝ)
    (hδ : 0<δ) (hd : δ<1) (H : τ (biased p q δ)=α) (C : τ (companion p q δ)=δ*α) :
    τ (p+q-1)=0 ∧ τ (p-q)=α := by
  simp only [biased,companion,map_add,map_smul,smul_eq_mul] at H C
  have h : (1-δ^2)*τ (p+q-1)=0 := by linarith only [C,congrArg (δ*·) H]
  have hz := (mul_eq_zero.mp h).resolve_left (by nlinarith [mul_pos (sub_pos.mpr hd) (by linarith : 0<1+δ)])
  exact ⟨hz,by rwa [hz,mul_zero,add_zero] at H⟩

/-- Realize the five source rows in a fixed amplification, with the
actual placements of both companion matrices (needed at second and third order). -/
theorem realize_source_clock_in (N M : FiniteModel) (φ : Matrix (Site I) (Site I) (Coeff N) →⋆ₐ[ℂ] Coeff M)
    (ht : ∀ z,(M.trace (φ z)).re=ampTrace N.trace z) (π : Option I ≃ Option I) (x : I → Coeff N) (bit : Option I → Coeff N)
    (hp : ∀ i, 0≤x i) (hfin : ∀ i,(spectrum ℝ (x i)).Finite) (hb : ∀ i,IsStarProjection (bit i))
    (γ r d t : ℝ) (hγ : 1<γ) (t0 : 0<t) (td : t<d) (d1 : d<1) (rng : ∀ i s,s ∈ spectrum ℝ (x i) → d≤s ∧ s≤1)
    (rec : ∀ h, level x (π.symm h)=γ • level x h-r • bit h) :
    ∃ P : Fin 5 → Coeff M,
      (∀ i,IsStarProjection (P i)) ∧
      P 4 = φ (horizontal bit) ∧
      companion (P 0) (P 1) d = φ (place (Equiv.refl _) (d • (1:Coeff N),fun i => off2 (correction d (x i)) (edge d (x i)))) ∧
      companion (P 2) (P 3) t = φ (place π (t • (1:Coeff N),fun i => off2 (correction t (x i)) (edge t (x i)))) ∧
      (M.trace (P 0+P 1-1)).re = 0 ∧ (M.trace (P 2+P 3-1)).re = 0 ∧
      (M.trace (P 0-P 1)).re = (Fintype.card (Site I):ℝ)⁻¹ ∧ (M.trace (P 2-P 3)).re = (Fintype.card (Site I):ℝ)⁻¹ ∧
      (biased (P 0) (P 1) d)⁺ = φ (horizontal (level x)) ∧ (biased (P 2) (P 3) t)⁺ = φ (horizontal (level x ∘ π.symm)) ∧
      (biased (P 0) (P 1) d)⁻ = φ (vertical x) ∧ (biased (P 2) (P 3) t)⁻ = φ (vertical x) ∧
      verticalAffine γ r (biased (P 0) (P 1) d) (biased (P 2) (P 3) t) (P 4) = -φ (vertical x) := by
  classical
  have sm (c : ℝ) (z : Matrix (Site I) (Site I) (Coeff N)) : φ (c • z) = c • φ z := by
    simp only [← Complex.coe_smul,map_smul]
  let T := realPartTrace M.trace.toLinearMap
  let U := realPartTrace N.trace.toLinearMap
  let α := (Fintype.card (Site I):ℝ)⁻¹
  have sumTrace (z : Matrix (Site I) (Site I) (Coeff N)) : T (φ z) = α * ∑ i,U (z i i) := by
    change (M.trace (φ z)).re = _
    rw [ht]; change _ * (∑ i,N.trace (z i i)).re = _; rw [Complex.re_sum]; rfl
  have lv (i : Option I) : 0 ≤ level x i := by cases i with | none => exact zero_le_one | some i => exact hp i
  have Vpos : 0 ≤ φ (vertical x) := image_diagonal_pos φ _ (fun i => by rcases i with i|i; exact le_rfl; exact hp i)
  have one : U 1=1 := congrArg Complex.re N.normalized
  have placePair (σ : Option I ≃ Option I) (δ : ℝ) (hδ : 0 < δ) (δ1 : δ<1) (g : ∀ i s,s∈spectrum ℝ (x i) → δ≤s ∧ s≤1) :
      ∃ p q : Coeff M, IsStarProjection p ∧ IsStarProjection q ∧
      companion p q δ=φ (place σ (δ • (1:Coeff N),fun i => off2 (correction δ (x i)) (edge δ (x i)))) ∧
      T (p+q-1)=0 ∧ T (p-q)=α ∧ (biased p q δ)⁺=φ (horizontal (level x ∘ σ.symm)) ∧ (biased p q δ)⁻=φ (vertical x) := by
    obtain ⟨p,q,pp,qq,H,C⟩ := source_pair σ x (fun i => (hp i).isSelfAdjoint) hfin δ hδ δ1 g
    have hH : biased (φ p) (φ q) δ = φ (horizontal (level x ∘ σ.symm)-vertical x) := by
      rw [← H,biased,map_add,sm,map_sub,map_sub,map_add,map_one]
    have hC : companion (φ p) (φ q) δ = φ (place σ (δ • (1:Coeff N),fun i => off2 (correction δ (x i)) (edge δ (x i)))) := by
      rw [← C,companion,map_add,sm,map_sub,map_sub,map_add,map_one]
    have traces := biased_marginals T (φ p) (φ q) δ α hδ δ1
      (by rw [hH,sumTrace,traced_level,one,mul_one]) (by rw [hC,sumTrace,traced_companion,one,mul_one,mul_comm])
    have parts := CFC.posPart_negPart_unique (hH.trans (map_sub ..)) (by rw [←map_mul,disjoint,map_zero])
      (image_diagonal_pos φ _ (fun i => by rcases i with i|i; exact lv _; exact le_rfl)) Vpos
    exact ⟨φ p,φ q,pp.map φ,qq.map φ,hC,traces.1,traces.2,parts⟩
  obtain ⟨p,q,hp₀,hq₀,c₀,s₀,m₀,e₀,n₀⟩ := placePair (Equiv.refl _) d (t0.trans td) d1 rng
  obtain ⟨p',q',hp₁,hq₁,c₁,s₁,m₁,e₁,n₁⟩ := placePair π t t0 (td.trans d1) (fun i s hs => ⟨td.le.trans (rng _ _ hs).1,(rng _ _ hs).2⟩)
  change (biased p q d)⁺=φ (horizontal (level x)) at e₀
  let digit := φ (horizontal bit)
  let P : Fin 5 → Coeff M := ![p,q,p',q',digit]
  refine ⟨P,?_,rfl,c₀,c₁,s₀,s₁,m₀,m₁,e₀,e₁,n₀,n₁,?_⟩
  · intro i; fin_cases i <;> first | exact hp₀ | exact hq₀ | exact hp₁ | exact hq₁ | exact (horizontal_projection bit hb).map φ
  · change verticalAffine γ r (biased p q d) (biased p' q' t) digit = _
    have h0 : biased p q d = φ (horizontal (level x))-φ (vertical x) := by rw [← e₀,← n₀]; exact (CFC.posPart_sub_negPart _ ((hp₀.isSelfAdjoint.sub hq₀.isSelfAdjoint).add ((IsSelfAdjoint.all _).smul ((hp₀.isSelfAdjoint.add hq₀.isSelfAdjoint).sub (IsSelfAdjoint.one _))))).symm
    have h1 : biased p' q' t = φ (horizontal (level x ∘ π.symm))-φ (vertical x) := by rw [← e₁,← n₁]; exact (CFC.posPart_sub_negPart _ ((hp₁.isSelfAdjoint.sub hq₁.isSelfAdjoint).add ((IsSelfAdjoint.all _).smul ((hp₁.isSelfAdjoint.add hq₁.isSelfAdjoint).sub (IsSelfAdjoint.one _))))).symm
    have he : horizontal (level x ∘ π.symm) = γ • horizontal (level x)-r • horizontal bit := by
      ext i j; by_cases e : i=j
      · subst j; rcases i with i|i <;> simp [horizontal,rec]
      · simp [horizontal,diagonal,e]
    have eh : φ (horizontal (level x ∘ π.symm)) = γ • φ (horizontal (level x)) - r • digit := by
      rw [he,map_sub,sm,sm]
    rw [verticalAffine,h0,h1,eh]
    match_scalars <;> field_simp [(sub_pos.mpr hγ).ne'] <;> ring

/-- All the source inputs to `five_rows_common_negative`, together with the
actual placements of both companion matrices (needed at second and third order). -/
theorem realize_source_clock (N : FiniteModel) (π : Option I ≃ Option I) (x : I → Coeff N) (bit : Option I → Coeff N)
    (hp : ∀ i, 0≤x i) (hfin : ∀ i,(spectrum ℝ (x i)).Finite) (hb : ∀ i,IsStarProjection (bit i))
    (γ r d t : ℝ) (hγ : 1<γ) (t0 : 0<t) (td : t<d) (d1 : d<1) (rng : ∀ i s,s ∈ spectrum ℝ (x i) → d≤s ∧ s≤1)
    (rec : ∀ h, level x (π.symm h)=γ • level x h-r • bit h) :
    ∃ (M : FiniteModel) (φ : Matrix (Site I) (Site I) (Coeff N) →⋆ₐ[ℂ] Coeff M) (P : Fin 5 → Coeff M),
      (∀ z,(M.trace (φ z)).re=ampTrace N.trace z) ∧ (∀ i,IsStarProjection (P i)) ∧
      P 4 = φ (horizontal bit) ∧
      companion (P 0) (P 1) d = φ (place (Equiv.refl _) (d • (1:Coeff N),fun i => off2 (correction d (x i)) (edge d (x i)))) ∧
      companion (P 2) (P 3) t = φ (place π (t • (1:Coeff N),fun i => off2 (correction t (x i)) (edge t (x i)))) ∧
      (M.trace (P 0+P 1-1)).re = 0 ∧ (M.trace (P 2+P 3-1)).re = 0 ∧
      (M.trace (P 0-P 1)).re = (Fintype.card (Site I):ℝ)⁻¹ ∧ (M.trace (P 2-P 3)).re = (Fintype.card (Site I):ℝ)⁻¹ ∧
      (biased (P 0) (P 1) d)⁺ = φ (horizontal (level x)) ∧ (biased (P 2) (P 3) t)⁺ = φ (horizontal (level x ∘ π.symm)) ∧
      (biased (P 0) (P 1) d)⁻ = φ (vertical x) ∧ (biased (P 2) (P 3) t)⁻ = φ (vertical x) ∧
      verticalAffine γ r (biased (P 0) (P 1) d) (biased (P 2) (P 3) t) (P 4) = -φ (vertical x) := by
  classical
  obtain ⟨M,φ,ht⟩ := represent_amp (J := Site I) N.algebra N.trace N.normalized N.cyclic
  obtain ⟨P,hP⟩ := realize_source_clock_in N M φ ht π x bit hp hfin hb γ r d t hγ t0 td d1 rng rec
  exact ⟨M,φ,P,ht,hP⟩

end SynchronousBinary.Six.Front
