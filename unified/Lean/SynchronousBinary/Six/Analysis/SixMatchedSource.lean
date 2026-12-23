import SynchronousBinary.Six.Analysis.SixMatchedSites

/-! The actual matched projection pairs on every site, and their trace biases.
The continuous functional calculus is applied separately to each level, so
levels or digits at different sites are not forced to commute. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Front
open Matrix
open scoped ComplexOrder CStarAlgebra
variable {I : Type} [Fintype I] [DecidableEq I] {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

def correction (δ : ℝ) (x : A) := cfc (fun t : ℝ => δ/t) x
def edge (δ : ℝ) (x : A) := cfc (fun t : ℝ => Real.sqrt ((1-t^2)*(1-(δ/t)^2))) x

omit [PartialOrder A] [StarOrderedRing A] in
private theorem level_plane {x : A} (hx : IsSelfAdjoint x) (hs : (spectrum ℝ x).Finite) (δ : ℝ) (d0 : 0<δ) (d1 : δ<1)
    (bound : ∀ t ∈ spectrum ℝ x, δ≤t ∧ t≤1) :
    ∃ p q : Matrix (Fin 2) (Fin 2) A, IsStarProjection p ∧ IsStarProjection q ∧
      diag2 x = ((p-q)+δ • (p+q-1)) ∧ off2 (correction δ x) (edge δ x) = (p+q-1)+δ • (p-q) := by
  let S := spectrum ℝ x
  let : Fintype S := hs.fintype
  let L : (S → ℝ) →ₐ[ℝ] C(S,ℝ) := {
    toFun f := ⟨f,continuous_of_discreteTopology⟩
    map_one' := rfl
    map_zero' := rfl
    map_mul' _ _ := rfl
    map_add' _ _ := rfl
    commutes' _ := rfl }
  let Φ := (cfcHom (R:=ℝ) hx).toAlgHom.comp L
  have sa (f : S → ℝ) : IsSelfAdjoint (Φ f) := by
    change IsSelfAdjoint ((cfcHom (R:=ℝ) hx) (L f))
    exact (show IsSelfAdjoint (L f) from IsSelfAdjoint.all _).map _
  have evalF (f : ℝ → ℝ) : Φ (fun s => f s.val) = cfc f x := by rw [cfc_apply f x hx (hs.continuousOn f)]; rfl
  obtain ⟨p,q,hp,hq,H,C⟩ := source_paired_plane Φ sa (fun s : S => s.val) δ d0 d1 (fun i => (bound _ i.property).1) (fun i => (bound _ i.property).2)
  have id : Φ (fun i : S => i.val) = x := cfcHom_id (R:=ℝ) hx
  exact ⟨p,q,hp,hq,id ▸ H, by simpa only [correction,edge,evalF (fun s : ℝ => δ/s),evalF (fun s : ℝ => Real.sqrt ((1-s^2)*(1-(δ/s)^2)))] using C⟩

omit [Fintype I] [DecidableEq I] [PartialOrder A] [StarOrderedRing A] in
private theorem pair_proj (r : A) (p : I → Matrix (Fin 2) (Fin 2) A) (hr : IsStarProjection r)
    (hp : ∀ i,IsStarProjection (p i)) : IsStarProjection ((r,p) : PlaneAlgebra I A) := by
  constructor
  · exact Prod.ext hr.isIdempotentElem.eq (funext fun i => (hp i).isIdempotentElem.eq)
  · exact Prod.ext hr.isSelfAdjoint.star_eq (funext fun i => (hp i).isSelfAdjoint.star_eq)

omit [PartialOrder A] [StarOrderedRing A] in
/-- Both equations specifying the source projection pair, including the unpaired
horizontal line. In particular, the second equation identifies its off-diagonal
blocks as the CFC edge functions, not just their trace. -/
theorem source_pair (π : Option I ≃ Option I) (x : I → A) (sa : ∀ i, IsSelfAdjoint (x i))
    (hs : ∀ i, (spectrum ℝ (x i)).Finite) (δ : ℝ) (d0 : 0<δ) (d1 : δ<1) (bound : ∀ i t, t ∈ spectrum ℝ (x i) → δ≤t ∧ t≤1) :
    ∃ p q : Matrix (Site I) (Site I) A, IsStarProjection p ∧ IsStarProjection q ∧
    ((p-q)+δ • (p+q-1)) = horizontal (level x ∘ π.symm) - vertical x ∧
    (p+q-1)+δ • (p-q) = place π (δ • (1:A),fun i => off2 (correction δ (x i)) (edge δ (x i))) := by
  choose p q hp hq hH hC using fun i => level_plane (sa i) (hs i) δ d0 d1 (bound i)
  let P : PlaneAlgebra I A := (1,p); let Q : PlaneAlgebra I A := (0,q)
  have hP : IsStarProjection P := pair_proj _ _ (IsStarProjection.one _) hp
  have hQ : IsStarProjection Q := pair_proj _ _ (IsStarProjection.zero _) hq
  have e₀ : (P-Q)+δ • (P+Q-1) = (1,fun i => diag2 (x i)) := by
    apply Prod.ext
    · change (1: A)-0+δ • (1+0-1)=1; simp
    · exact funext fun i => (hH i).symm
  have e₁ : (P+Q-1)+δ • (P-Q) = (δ • (1:A),fun i => off2 (correction δ (x i)) (edge δ (x i))) := by
    apply Prod.ext
    · change 1+0-1+δ • (1-0)=δ • (1:A); simp
    · exact funext fun i => (hC i).symm
  refine ⟨place π P,place π Q,hP.map (place π),hQ.map (place π),?_,?_⟩
  · rw [← place_levels π x,← e₀];  simp only [map_add,map_sub,map_smul,map_one]
  · rw [← e₁]; simp only [map_add,map_sub,map_smul,map_one]

omit [PartialOrder A] [StarOrderedRing A] in
theorem traced_level (τ : A →ₗ[ℝ] ℝ) (π : Option I ≃ Option I) (x : I → A) :
    (∑ i,τ ((horizontal (level x ∘ π.symm) - vertical x) i i)) = τ 1 := by
  rw [← place_levels,place_diagonal_sum]; simp [diag2]

omit [PartialOrder A] [StarOrderedRing A] in
theorem traced_companion (τ : A →ₗ[ℝ] ℝ) (π : Option I ≃ Option I) (δ : ℝ) (x : I → A) :
    (∑ i,τ ((place π (δ • (1:A), fun i => off2 (correction δ (x i)) (edge δ (x i)))) i i)) = δ*τ 1 := by
  rw [place_diagonal_sum]; simp [off2]

end SynchronousBinary.Six.Front
