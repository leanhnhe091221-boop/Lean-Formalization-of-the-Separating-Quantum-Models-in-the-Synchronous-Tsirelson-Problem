import SynchronousBinary.Six.Analysis.SixReachablePhases

/-! A conditional six-row path test with a purely scalar separation hypothesis.
No phase projections, commuting competitor, trace-comparison oracle or matrix
approximation assumption is required as input. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Front
open Matrix MatrixAnalysis Filter
open scoped CStarAlgebra ComplexOrder

/-- If the scalar phase residues do not collide, the sixth test produces one
matrix ultraproduct with recovered phases and a dominating positive-part trace
for the compressed path pencil. The concrete clock-word and continuum integral
construction are *not* assumed by the finite-dimensional operator argument. -/
theorem recovered_clock_test (eq : qa (Fin 6)=qc (Fin 6)) {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (N : FiniteModel) (π : Option I ≃ Option I) (x : I → Coeff N) (bit : Option I → Coeff N)
    (hp : ∀ i,0≤x i) (hs : ∀ i,(spectrum ℝ (x i)).Finite) (bp : ∀ i,IsStarProjection (bit i)) (cm : ∀ o,Commute (level x o) (bit o))
    (γ r d v u a b c : ℝ) (hg : 1<γ) (hr : 0<r) (r1 : r<1) (d0 : 0<d) (d1 : d<1)
    (rng : ∀ i s,s∈spectrum ℝ (x i) → d≤s ∧ s≤1) (rec : ∀ o,level x (π.symm o)=γ • level x o-r • bit o)
    (v0 : 0<v) (v1 : v<1) (half : v≠1/2) (choice : u*d= -(v*(1-v))*γ⁻¹) (R : Subring ℝ) (gR : γ∈R)
    (sep : ∀ i j : Fin (Fintype.card (Option I)),i≠j → ∀ z∈R,γ^i.val-γ^j.val≠r*z) :
    let α := (Fintype.card (Site I):ℝ)⁻¹; let J := Fin (Fintype.card (Option I))
    ∃ (A : FiniteModel) (φ : Matrix (Site I) (Site I) (Coeff N) →⋆ₐ[ℂ] Coeff A) (S : SourceClock φ π x bit γ r d),
    (∀ z,(A.trace (φ z)).re=ampTrace N.trace z) ∧
    ∃ (k : ℕ → ℕ) (hk : ∀ n,0<k n) (U : Ultrafilter ℕ), (U : Filter ℕ)≤atTop ∧
    ∃ G : Geometry (matrixVonNeumannAlgebra k hk U) (matrixFinitePositiveTrace k hk U) γ r d α,
      Rows.Observed S.G G ∧ Commute G.D G.S.B ∧
      (∃ (p : S.G.Phases J) (q : G.Phases J), ∀ i : J,p.q i=S.G.orbit i.val ∧ q.q i=G.orbit i.val) ∧
      S.G.trace (S.G.pathPencil (v*u) a b c)⁺≤G.trace (G.pathPencil (v*u) a b c)⁺ := by
  classical
  obtain ⟨A,φ,ht⟩ := represent_amp (J := Site I) N.algebra N.trace N.normalized N.cyclic
  obtain ⟨S⟩ := build_source_clock φ ht π x bit hp bp γ r d d0 d1.le rng rec
  obtain ⟨k,hk,U,free,G,obs,com,_,pc⟩ := S.phase_path_comparison eq ht hp hs bp cm hg hr r1 d0 d1 rng rec v0 v1 half choice a b c
  let K := Fintype.card (Option I); let α := (Fintype.card (Site I):ℝ)⁻¹
  have hK : 2≤K := by change 2≤Fintype.card (Option I); rw [Fintype.card_option]; have h := Fintype.card_pos (α := I); omega
  have mass : (K:ℝ)*α=(1+α)/2 := by
    simp only [K,α,Site,Fintype.card_sum,Fintype.card_option,Nat.cast_add,Nat.cast_one]
    field_simp [(by positivity : (Fintype.card I:ℝ)+1+Fintype.card I≠0)]; ring
  have dis (i j : Fin K) (e : i≠j) := Geometry.disjoint_of_residues R gR (sep i j e)
  obtain ⟨p,pe,_⟩ := S.G.recover_phases A.cyclic A.faithful (S.digit_commutes cm) K hK mass dis
  obtain ⟨q,qe,_⟩ := G.recover_phases (matrixFiniteTrace_mul_comm k hk U) (fun z=>(matrixFiniteTrace_faithful k hk U z).mp) com K hK mass dis
  exact ⟨A,φ,S,ht,k,hk,U,free,G,obs,com,⟨p,q,fun i=>⟨pe i,qe i⟩⟩,pc p q⟩

end SynchronousBinary.Six.Front
