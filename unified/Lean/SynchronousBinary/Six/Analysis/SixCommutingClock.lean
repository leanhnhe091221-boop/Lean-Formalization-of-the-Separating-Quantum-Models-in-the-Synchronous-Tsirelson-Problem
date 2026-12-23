import SynchronousBinary.Six.Clocks.SixClockSequence
import SynchronousBinary.Six.Analysis.SixLimitReadings

/-! Passage to the further tracial ultraproduct in the six-row test. A *single*
concrete tracial matrix ultraproduct has exact digit commutation, the measured
inverse pairings, both complete matchings and the dominating cubic statistic. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Front
open Matrix MatrixAnalysis Filter
open scoped Topology
variable {I : Type} [Fintype I] [DecidableEq I] {N M : FiniteModel} {γ r d v u κ a b : ℝ}
variable {φ : Matrix (Site I) (Site I) (Coeff N) →⋆ₐ[ℂ] Coeff M} {π : Option I ≃ Option I} {x : I → Coeff N} {bit : Option I → Coeff N}

/-- Matrix-realizable comparison at the **commuting** third-order limit. This
does not assume phase recovery, or the later limit over the length of the clock. -/
theorem SourceClock.commuting_comparison (A : SourceClock φ π x bit γ r d) (eq : qa (Fin 6)=qc (Fin 6))
    (ht : ∀ z,(M.trace (φ z)).re=ampTrace N.trace z) (hp : ∀ i,0≤x i) (hs : ∀ i,(spectrum ℝ (x i)).Finite) (bp : ∀ i,IsStarProjection (bit i))
    (cm : ∀ o,Commute (level x o) (bit o)) (hg : 1<γ) (hr : 0<r) (r1 : r<1) (d0 : 0<d) (d1 : d<1) (rng : ∀ i s,s∈spectrum ℝ (x i) → d≤s ∧ s≤1)
    (rec : ∀ o,level x (π.symm o)=γ • level x o-r • bit o) (v0 : 0<v) (v1 : v<1) (choice : u*d= -(v*(1-v))*γ⁻¹) :
    ∃ (k : ℕ → ℕ) (hk : ∀ n,0<k n) (U : Ultrafilter ℕ), (U : Filter ℕ)≤atTop ∧
      ∃ G : Geometry (matrixVonNeumannAlgebra k hk U) (matrixFinitePositiveTrace k hk U) γ r d (Fintype.card (Site I):ℝ)⁻¹,
        Rows.Observed A.G G ∧ Commute G.D G.S.B ∧ A.G.cubicScore v u κ a b≤G.cubicScore v u κ a b := by
  obtain ⟨C,obs,pen,err,er,bound⟩ := A.test_sequence (κ := κ) (a := a) (b := b) eq ht hp hs bp cm hg hr r1 d0 d1 rng rec v0 v1 choice
  obtain ⟨L⟩ := DoubleLimit.exists_geometry C
  let k := DoubleLimit.flatDims C; let hk := DoubleLimit.flatPos C; let U := DoubleLimit.flatU
  have z : L.G.penalty=0 := tendsto_nhds_unique (L.penalty_tendsto d0 d1.le hr.le) (pen.mono_left Nat.hyperfilter_le_atTop)
  have tr (z w) := matrixFiniteTrace_mul_comm k hk U z w
  have faith (z) := (matrixFiniteTrace_faithful k hk U z).mp
  have cm' := (L.G.second_order_penalty tr faith v u κ a b hg hr d0 d1.le v0 v1 choice).2.2.2.1.mp z
  refine ⟨k,hk,U,DoubleLimit.flatU_atTop,L.G,L.observed A.G d0 d1.le obs,cm',?_⟩
  have score := (L.cubic_tendsto d0 d1.le hr.le v u κ a b).add (er.mono_left Nat.hyperfilter_le_atTop)
  rw [add_zero] at score; exact ge_of_tendsto' score bound

end SynchronousBinary.Six.Front
