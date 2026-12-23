import SynchronousBinary.Six.Analysis.SixSourceGeometry
import SynchronousBinary.Six.Geometry.SixCubicReading

/-! The fixed explicit source and its tested matrix competitors satisfy the two
finite-scale inequalities preceding the second tracial limit in `front.tex`. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Front
open Matrix MatrixAnalysis Filter
open scoped CStarAlgebra ComplexOrder

/-- A geometric tuple in a genuine tracial matrix ultraproduct. The exact
quotient presentation is retained for passage to a second matrix limit. -/
structure MatrixClock (γ r d α : ℝ) where
  dims : ℕ → ℕ
  hd : ∀ n,0<dims n
  M : VonNeumannAlgebra (MatrixTraceHilbert dims hd (hyperfilter ℕ))
  τ : M.toStarSubalgebra →ₚ[ℂ] ℂ
  quotient : MatrixTracialQuotient dims (hyperfilter ℕ : Filter ℕ) ≃⋆ₐ[ℂ] M.toStarSubalgebra
  preserves : ∀ z,τ (quotient z)=matrixUltratrace dims hd (hyperfilter ℕ) z
  unit : τ 1=1
  tr : ∀ a b,τ (a*b)=τ (b*a)
  faithful : ∀ x,τ (star x*x)=0 → x=0
  G : Geometry M τ γ r d α

variable {I : Type} [Fintype I] [DecidableEq I] {N M : FiniteModel} {γ r d v u κ a b : ℝ}
variable {φ : Matrix (Site I) (Site I) (Coeff N) →⋆ₐ[ℂ] Coeff M} {π : Option I ≃ Option I} {x : I → Coeff N} {bit : Option I → Coeff N}

theorem SourceClock.digit_commutes (A : SourceClock φ π x bit γ r d) (cm : ∀ i,Commute (level x i) (bit i)) : Commute A.G.D A.G.S.B := by
  rw [A.base,A.digit]; apply Commute.map
  change horizontal (level x)*horizontal bit=horizontal bit*horizontal (level x)
  rw [horizontal,horizontal,diagonal_mul_diagonal,diagonal_mul_diagonal]; congr 1; funext i
  cases i with | inl j => exact (cm j).eq | inr j => rfl

/-- Start with six-question equality, not an assumed comparison of cubic
scores. The source clock does not depend on t. The *same* matrix tuple matches
its inverse measurements, has O(t) penalty and achieves its cubic score up to O(t). -/
theorem SourceClock.test_at_scale (A : SourceClock φ π x bit γ r d) (eq : qa (Fin 6)=qc (Fin 6))
    (ht : ∀ z,(M.trace (φ z)).re=ampTrace N.trace z) (hp : ∀ i,0≤x i) (hs : ∀ i,(spectrum ℝ (x i)).Finite) (bp : ∀ i,IsStarProjection (bit i))
    (cm : ∀ o,Commute (level x o) (bit o)) (hg : 1<γ) (hr : 0<r) (r1 : r<1) (d1 : d<1) (rng : ∀ i s,s∈spectrum ℝ (x i) → d≤s ∧ s≤1)
    (rec : ∀ o,level x (π.symm o)=γ • level x o-r • bit o) {t : ℝ} (t0 : 0<t) (td : t<d)
    (v0 : 0<v) (v1 : v<1) (choice : u*d= -(v*(1-v))*γ⁻¹) (sd : eBound d (frameBound d v u κ a b)*t^2≤d/2) (sr : eBound d (frameBound d v u κ a b)*t^2≤r/2) :
    ∃ T : MatrixClock γ r d (Fintype.card (Site I):ℝ)⁻¹, Rows.Observed A.G T.G ∧ 0≤T.G.penalty ∧
      v^2*(1-r^2)*T.G.penalty≤t*(2*cubicBound d v u κ a b+2*|replacementBound d v u κ a b r|) ∧
      A.G.cubicScore v u κ a b≤T.G.cubicScore v u κ a b+2*replacementBound d v u κ a b r*t := by
  obtain ⟨P,pP,digit,c₀,c₁,s₀,s₁,m₀,m₁,e₀,e₁,n₀,n₁,aff⟩ := realize_source_clock_in N M φ ht π x bit hp hs bp γ r d t hg t0 td d1 rng rec
  have pos (s : ℝ) (i : I) : 0≤edge s (x i) := cfc_nonneg (fun _ _ => Real.sqrt_nonneg _)
  obtain ⟨R,e,g⟩ := A.G.realizeRows M.cyclic P pP t0 td d1 (A.digit.trans digit.symm) (A.base.trans e₀.symm) (A.next.trans e₁.symm) (A.vert.trans n₀.symm) (A.vert.trans n₁.symm)
    (by rw [A.vert,aff]) (by rw [c₀]; exact A.polar₀ _ _ _ (pos d)) (by rw [c₁]; exact A.polar₁ _ _ _ (pos t))
  let α := (Fintype.card (Site I):ℝ)⁻¹
  obtain ⟨T⟩ := frame_test eq M P pP γ r d t α v u κ a b hg hr t0 td d1 (by dsimp [α]; positivity) s₀ s₁ m₀ m₁ (n₀.trans n₁.symm) (n₀ ▸ aff)
  let S : Rows T.M T.τ γ r d t α := ⟨T.Q,T.projection,T.frame,T.affine⟩
  let C : MatrixClock γ r d α := ⟨T.dims,T.hd,T.M,T.τ,T.quotient,T.preserves,T.unit,T.tr,T.faithful,S.geometry⟩
  have matchQ (i j) : M.trace (R.Q i*R.Q j)=T.τ (S.Q i*S.Q j) := by rw [e]; exact (T.matched i j).symm
  have measured : R.reading v u κ a b≤S.reading v u κ a b := by change (M.trace (pencil 1 R.Q γ r d t v u κ a b)⁺).re≤_; rw [e]; exact T.test
  have obs := R.matched_readings S M.cyclic T.tr (M.normalized.trans T.unit.symm) matchQ t0 td d1
  have bounds := R.two_estimates S M.normalized T.unit M.cyclic T.tr M.faithful T.faithful matchQ measured (g ▸ A.digit_commutes cm) hg hr r1 t0 td d1 v0 v1 choice sd sr
  rw [g] at obs bounds
  exact ⟨C,obs,bounds⟩

end SynchronousBinary.Six.Front
