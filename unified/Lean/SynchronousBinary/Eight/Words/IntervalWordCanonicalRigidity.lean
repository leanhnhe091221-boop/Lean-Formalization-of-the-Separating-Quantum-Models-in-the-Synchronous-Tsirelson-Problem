import SynchronousBinary.Eight.Words.IntervalWordClockRigidity
import SynchronousBinary.Eight.Compression.CanonicalAmplificationTraceStructure

/-! Actual-word rigidity in the canonical matrix amplification used by the
replacement and comparison theorems, with its trace structure derived. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace SynchronousBinary.IntervalWord
open VonNeumannFactor VonNeumannProjection HilbertMatrix MatrixSpectral
open scoped ComplexOrder

theorem cycle_clock_canonical_rigidity {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (hfactor : IsFactor M) (hdiffuse : Diffuse M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0) (hτ : τ 1=1)
    (hnormal : NormalOnPositive M τ)
    (P : Fin 6 → M.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i))
    (hmatch : ∀ i j, τ (P i*P j)=ClockScalar.trace (cycleClock S p R i*cycleClock S p R j)) :
    ∃ (L : M.toStarSubalgebra) (_hL : IsStarProjection L),
      let K := (L:H →L[ℂ] H).range.topologicalClosure
      ∃ (N : VonNeumannAlgebra K)
        (Φ : M.toStarSubalgebra ≃⋆ₐ[ℂ]
          Matrix (Cycle S p R ⊕ Cycle S p R) (Cycle S p R ⊕ Cycle S p R) N.toStarSubalgebra)
        (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ),
        IsFactor N ∧ NormalOnPositive N ρ ∧ ρ 1=1 ∧
        (∀ a b, ρ (a*b)=ρ (b*a)) ∧ (∀ a, ρ (star a*a)=0 → a=0) ∧
        let Ψ := amplificationEquiv (I := Cycle S p R ⊕ Cycle S p R) N
        let F := Φ.trans Ψ
        let U := representedTrace Ψ ρ
        (∀ a, U (F a)=(2*(word m S p R).length:ℂ)*τ a) ∧
        (∀ a : Fin 6, F (P a)=Ψ (scalarEmbedding (cycleClock S p R a))) ∧
        (∀ a, U (star a*a)=0 → a=0) ∧ Diffuse (amplification (I := Cycle S p R ⊕ Cycle S p R) N) ∧
        NormalOnPositive (amplification (I := Cycle S p R ⊕ Cycle S p R) N) U ∧
        NormalOnProjections (amplification (I := Cycle S p R ⊕ Cycle S p R) N) U := by
  obtain ⟨L,hL,N,Φ,ρ,hN,hn,hρ,hρtr,hρfaith,ht,hcoords⟩ :=
    cycle_clock_rigidity hm S p hS R M hfactor τ htr hf hτ hnormal P hP hmatch
  have hw : 0<(word m S p R).length :=
    lt_of_le_of_lt (Nat.zero_le _) (start_lt S p R ⟨0,hm⟩)
  have hd : (0:ℝ)<2*(word m S p R).length := mul_pos (by norm_num) (Nat.cast_pos.mpr hw)
  obtain ⟨htrace,hfaith,hdiff,hnpos,hnproj⟩ := canonical_amplification_trace_structure
    M N Φ τ ρ (2*(word m S p R).length) hd (by simpa only [Complex.ofReal_mul,
      Complex.ofReal_ofNat,Complex.ofReal_natCast] using ht) hf hnormal hdiffuse
  refine ⟨L,hL,N,Φ,ρ,hN,hn,hρ,hρtr,hρfaith,?_,?_,hfaith,hdiff,hnpos,hnproj⟩
  · simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_natCast] using htrace
  · intro a
    change amplificationEquiv N (Φ (P a))=amplificationEquiv N (scalarEmbedding (cycleClock S p R a))
    congr 1
    rw [hcoords]
    apply Matrix.ext
    intro i j
    exact (scalarEmbedding_apply (A := N.toStarSubalgebra) _ i j).symm

end SynchronousBinary.IntervalWord
