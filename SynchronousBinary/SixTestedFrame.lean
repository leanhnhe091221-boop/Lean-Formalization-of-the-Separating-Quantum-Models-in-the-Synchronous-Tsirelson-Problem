import SynchronousBinary.SixFiveFrame
import SynchronousBinary.SixVariationalTest

/-! The actual sixth projection tests the single manuscript pencil L_t. Recover
both polar matchings and the common negative support in that *same* competitor.
Only five prescribed rows occur in the affine expression. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
noncomputable section
namespace SynchronousBinary.Six.Front
open MatrixAnalysis Filter VonNeumannOrder
open scoped ComplexOrder CStarAlgebra Ring

/-- Homogeneous version of the affine pencil, with its unit supplied explicitly
so one can also evaluate it in coefficient space. -/
def pencil {A : Type*} [AddCommGroup A] [Module ℝ A] (one : A) (P : Fin 5 → A)
    (γ r d t v u κ a b : ℝ) : A :=
  let h₀ := (P 0-P 1)+d • (P 0+P 1-one)
  let h₁ := (P 2-P 3)+t • (P 2+P 3-one)
  let c₀ := (P 0+P 1-one)+d • (P 0-P 1)
  let c₁ := (P 2+P 3-one)+t • (P 2-P 3)
  let Y := -((γ-1)⁻¹ • (γ • h₀-h₁-r • P 4))
  let D := h₀+Y; let X := h₁+Y
  Y - r • P 4 + (v*t) • c₁ + t^2 • (u • c₀+κ • c₁-v^2 • X) + t^3 • (a • one+b • D-(2*v*κ) • X)

private abbrev Weights5 := ℝ × (Fin 5 → ℝ)
private def intercept : Weights5 := (1,0)
private def variableRow (i : Fin 5) : Weights5 := (0,Pi.single i 1)
private def eval5 {A : Type*} [AddCommGroup A] [Module ℝ A] (one : A) (P : Fin 5 → A) : Weights5 →ₗ[ℝ] A where
  toFun w := w.1 • one+∑ i,w.2 i • P i
  map_add' u v := by simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_smul,Finset.sum_add_distrib]; abel
  map_smul' c w := by simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,smul_add,Finset.smul_sum,mul_smul,RingHom.id_apply]

private theorem eval_pencil {A : Type*} [AddCommGroup A] [Module ℝ A] (one : A) (P : Fin 5 → A) (γ r d t v u κ a b : ℝ) :
    eval5 one P (pencil intercept variableRow γ r d t v u κ a b) = pencil one P γ r d t v u κ a b := by
  have ev (i) : eval5 one P (variableRow i) = P i := by simp [eval5,variableRow,Pi.single_apply,ite_smul]
  have unit : eval5 one P intercept=one := by simp [eval5,intercept]
  simp only [pencil,map_add,map_sub,map_neg,map_smul,unit,ev]

structure Tester (N : FiniteModel) (P : Fin 5 → Coeff N) (γ r d t α v u κ a b : ℝ) where
  dims : ℕ → ℕ
  hd : ∀ n, 0<dims n
  M : VonNeumannAlgebra (MatrixTraceHilbert dims hd (hyperfilter ℕ))
  τ : M.toStarSubalgebra →ₚ[ℂ] ℂ
  quotient : MatrixTracialQuotient dims (hyperfilter ℕ : Filter ℕ) ≃⋆ₐ[ℂ] M.toStarSubalgebra
  preserves : ∀ z,τ (quotient z)=matrixUltratrace dims hd (hyperfilter ℕ) z
  factor : VonNeumannFactor.IsFactor M
  diffuse : VonNeumannProjection.Diffuse M
  normal : VonNeumannProjection.NormalOnPositive M τ
  unit : τ 1=1
  tr : ∀ x y,τ (x*y)=τ (y*x)
  faithful : ∀ x,τ (star x*x)=0 → x=0
  Q : Fin 5 → M.toStarSubalgebra
  projection : ∀ i,IsStarProjection (Q i)
  matched : ∀ i j,τ (Q i*Q j)=N.trace (P i*P j)
  frame : FiveFrame M τ (biased (Q 0) (Q 1) d) (biased (Q 2) (Q 3) t)
    (companion (Q 0) (Q 1) d) (companion (Q 2) (Q 3) t) (Q 4) γ r d t α
  affine : verticalAffine γ r (biased (Q 0) (Q 1) d) (biased (Q 2) (Q 3) t) (Q 4) = -(biased (Q 0) (Q 1) d)⁻
  test : (N.trace (pencil 1 P γ r d t v u κ a b)⁺).re ≤ (τ (pencil 1 Q γ r d t v u κ a b)⁺).re

/-- Only the clock rows with this common negative part need approximation. -/
def StructuredApproximation : Prop :=
  ∀ (N : FiniteModel) (P : Fin 5 → Coeff N), (∀ i, IsStarProjection (P i)) →
    ∀ γ r d t : ℝ, 1 < γ → 0 < r → r < 1 → 0 < t → t < d → d < 1 →
    (biased (P 0) (P 1) d)⁻ = (biased (P 2) (P 3) t)⁻ →
    verticalAffine γ r (biased (P 0) (P 1) d) (biased (P 2) (P 3) t) (P 4) =
      -(biased (P 0) (P 1) d)⁻ →
    ∀ R, IsStarProjection R → MatrixApproximable
      (fun i j => (N.trace (Fin.snoc P R i * Fin.snoc P R j)).re)

theorem frame_test (eq : StructuredApproximation) (N : FiniteModel) (P : Fin 5 → Coeff N)
    (hp : ∀ i,IsStarProjection (P i)) (γ r d t α v u κ a b : ℝ) (g1 : 1<γ) (r0 : 0<r) (r1 : r<1) (t0 : 0<t) (td : t<d) (d1 : d<1) (a0 : 0≤α)
    (s₀ : (N.trace (P 0+P 1-1)).re=0) (s₁ : (N.trace (P 2+P 3-1)).re=0)
    (m₀ : (N.trace (P 0-P 1)).re=α) (m₁ : (N.trace (P 2-P 3)).re=α)
    (neg : (biased (P 0) (P 1) d)⁻=(biased (P 2) (P 3) t)⁻)
    (aff : verticalAffine γ r (biased (P 0) (P 1) d) (biased (P 2) (P 3) t) (P 4) = -(biased (P 0) (P 1) d)⁻) :
    Nonempty (Tester N P γ r d t α v u κ a b) := by
  let w := pencil intercept variableRow γ r d t v u κ a b
  obtain ⟨dims,hd,M,τ,Φ,Q,fac,dif,hτ,tr,faith,norm,pres,hQ,matchQ,test⟩ := five_projection_test_in_ultraproduct N.algebra N.trace N.normalized N.cyclic P hp w.1 w.2
    (eq N P hp γ r d t g1 r0 r1 t0 td d1 neg aff)
  have unit : N.trace 1=τ 1 := N.normalized.trans hτ.symm
  have hdg (i) : τ (Q i)=N.trace (P i) := by simpa only [(hQ i).isIdempotentElem.eq,(hp i).isIdempotentElem.eq] using matchQ i i
  have sum (i j) : τ (Q i+Q j-1)=N.trace (P i+P j-1) := by rw [map_sub,map_sub,map_add,map_add,hdg,hdg,unit]
  have diff (i j) : τ (Q i-Q j)=N.trace (P i-P j) := by rw [map_sub,map_sub,hdg,hdg]
  obtain ⟨n,e,bz,rec⟩ := five_rows_common_negative N.trace τ unit N.cyclic tr faith P Q hp hQ (fun i j => (matchQ i j).symm) γ r d t g1 r0 s₀ s₁ neg aff
  obtain ⟨frame⟩ := recover_frame M τ fac dif (VonNeumannProjection.positive_normality_implies_projection_normality M τ norm) hτ tr faith Q hQ γ r d t α t0 td d1 a0
    (by rw [sum,s₀]) (by rw [sum,s₁]) (by rw [diff,m₀]) (by rw [diff,m₁]) n bz rec
  refine ⟨⟨dims,hd,M,τ,Φ,pres,fac,dif,norm,hτ,tr,faith,Q,hQ,matchQ,frame,e,?_⟩⟩
  change (N.trace (eval5 1 P w)⁺).re ≤ (τ (eval5 1 Q w)⁺).re at test
  simpa only [w,eval_pencil] using test

/-- Assuming equality at six, each concrete finite-level path gives the
manuscript's two shifted source pairs, fifth digit, and a tested competitor in a
matrix tracial ultraproduct with the full five-row geometry. -/
theorem tested_source_clock (eq : StructuredApproximation) {I : Type} [Fintype I] [DecidableEq I]
    (N : FiniteModel) (π : Option I ≃ Option I) (x : I → Coeff N) (bit : Option I → Coeff N) (hp : ∀ i,0≤x i)
    (hs : ∀ i,(spectrum ℝ (x i)).Finite) (hb : ∀ i,IsStarProjection (bit i)) (γ r d t v u κ a b : ℝ)
    (g1 : 1<γ) (r0 : 0<r) (r1 : r<1) (t0 : 0<t) (td : t<d) (d1 : d<1) (rng : ∀ i s,s∈spectrum ℝ (x i) → d≤s ∧ s≤1)
    (rec : ∀ h,level x (π.symm h)=γ • level x h-r • bit h) :
    ∃ (M : FiniteModel) (φ : Matrix (Site I) (Site I) (Coeff N) →⋆ₐ[ℂ] Coeff M) (P : Fin 5 → Coeff M),
      (∀ z,(M.trace (φ z)).re=ampTrace N.trace z) ∧ P 4=φ (horizontal bit) ∧
      companion (P 0) (P 1) d=φ (place (Equiv.refl _) (d • (1:Coeff N),fun i => off2 (correction d (x i)) (edge d (x i)))) ∧
      companion (P 2) (P 3) t=φ (place π (t • (1:Coeff N),fun i => off2 (correction t (x i)) (edge t (x i)))) ∧
      (biased (P 0) (P 1) d)⁺=φ (horizontal (level x)) ∧ (biased (P 2) (P 3) t)⁺=φ (horizontal (level x ∘ π.symm)) ∧
      (biased (P 0) (P 1) d)⁻=φ (vertical x) ∧ (biased (P 2) (P 3) t)⁻=φ (vertical x) ∧
      Nonempty (Tester M P γ r d t (Fintype.card (Site I):ℝ)⁻¹ v u κ a b) := by
  obtain ⟨M,φ,P,hφ,pP,digit,c₀,c₁,s₀,s₁,m₀,m₁,e₀,e₁,n₀,n₁,aff⟩ := realize_source_clock N π x bit hp hs hb γ r d t g1 t0 td d1 rng rec
  exact ⟨M,φ,P,hφ,digit,c₀,c₁,e₀,e₁,n₀,n₁,frame_test eq M P pP γ r d t _ v u κ a b g1 r0 r1 t0 td d1 (by positivity) s₀ s₁ m₀ m₁ (n₀.trans n₁.symm) (n₀ ▸ aff)⟩

end SynchronousBinary.Six.Front
