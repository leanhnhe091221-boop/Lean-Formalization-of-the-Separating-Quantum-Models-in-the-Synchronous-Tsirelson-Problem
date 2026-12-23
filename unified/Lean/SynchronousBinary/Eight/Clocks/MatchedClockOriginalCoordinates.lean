import SynchronousBinary.Eight.Clocks.MatchedClockSixVonNeumann
import SynchronousBinary.Eight.Clocks.ClockOrbitEquiv
import SynchronousBinary.Eight.Clocks.ClockScalarRelabel
import SynchronousBinary.Matrix.Analysis.MatrixReindexStar

/-! The raw six-projection rigidity conclusion in the original scalar model's
label set, with one trace-preserving matrix star equivalence identifying all six. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000
noncomputable section
namespace SynchronousBinary.ProjectionDifference
open scoped ComplexOrder CStarAlgebra
open VonNeumannOrder VonNeumannFactor
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype I] [DecidableEq I]

theorem matched_clock_original_coordinates (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0) (hτ : τ 1=1)
    (hnormal : VonNeumannProjection.NormalOnPositive M τ)
    (P : Fin 6 → M.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i))
    (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (r : ℝ) (hr : 1<r)
    (hx : ∀ i, 0<x i) (hx1 : ∀ i, x i≤1) (hlevels : Function.Injective x)
    (hrec : ∀ i, x (π.symm i)=2*x i-r*(if e i then 1 else 0))
    (i₀ : I) (h₀ : x i₀=1)
    (hcycle : Function.Injective (fun n : Fin (Fintype.card I) => (π.symm^(n:ℕ)) i₀))
    (hmatch : ∀ i j, τ (P i*P j)=ClockScalar.trace
      (ClockScalar.allSix x π e i₀ i*ClockScalar.allSix x π e i₀ j)) :
    ∃ (L : M.toStarSubalgebra) (_hL : IsStarProjection L),
      let K := (L:H →L[ℂ] H).range.topologicalClosure
      ∃ (N : VonNeumannAlgebra K)
        (Φ : M.toStarSubalgebra ≃⋆ₐ[ℂ] Matrix (I ⊕ I) (I ⊕ I) N.toStarSubalgebra)
        (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ),
        IsFactor N ∧ VonNeumannProjection.NormalOnPositive N ρ ∧ ρ 1=1 ∧
        (∀ a b, ρ (a*b)=ρ (b*a)) ∧ (∀ a, ρ (star a*a)=0 → a=0) ∧
        (∀ a, τ a=1/(2*Fintype.card I:ℂ)*(∑ i, ρ (Φ a i i))) ∧
        (∀ a : Fin 6, Φ (P a)=(fun i j => ClockScalar.allSix x π e i₀ a i j • (1:N.toStarSubalgebra))) := by
  obtain ⟨V₀,V₁,U,L,hL,N,Φ₀,ρ,hN,hn,hρ1,hρtr,hρfaith,hK,
    hi₀,hf₀,hY₀,hi₁,hf₁,hY₁,hU,hUi,hUf,hLE,hAL,htL,hEFone,hq₀,hq₁,hZ,
    hΦ₀,hA,hB,htrace,hpc,hqc,hpc₂,hqc₂,hzc⟩ :=
    matched_clock_six_von_neumann_coordinates M hfactor τ htr hf hτ hnormal
      P hP x π e r hr hx hx1 hlevels hrec i₀ h₀ hcycle hmatch
  obtain ⟨β,hβ,hβ0,hβπ⟩ := ClockDynamics.exists_orbit_equiv π i₀ hcycle
  let j₀ : Fin (Fintype.card I) := ⟨0,Fintype.card_pos_iff.mpr ⟨i₀⟩⟩
  have hz : (fun i : Fin (Fintype.card I) => x ((π.symm^(i:ℕ)) i₀))=x ∘ β := by
    funext i
    simp only [Function.comp_apply,hβ]
  have he : (fun i : Fin (Fintype.card I) => e ((π.symm^(i:ℕ)) i₀))=e ∘ β := by
    funext i
    simp only [Function.comp_apply,hβ]
  have hAll (a : Fin 6) : Φ₀ (P a)=(fun i j =>
      ClockScalar.allSix (x ∘ β) (finRotate (Fintype.card I)).symm (e ∘ β) j₀ a i j • (1:N.toStarSubalgebra)) := by
    fin_cases a
    · change Φ₀ (P 0)=(fun i j => ClockScalar.p (x ∘ β) (Equiv.refl _) i j • (1:N.toStarSubalgebra))
      simpa only [hz] using hpc
    · change Φ₀ (P 1)=(fun i j => ClockScalar.q (x ∘ β) (Equiv.refl _) i j • (1:N.toStarSubalgebra))
      simpa only [hz] using hqc
    · change Φ₀ (P 2)=(fun i j => ClockScalar.p (x ∘ β) (finRotate (Fintype.card I)).symm i j • (1:N.toStarSubalgebra))
      simpa only [hz] using hpc₂
    · change Φ₀ (P 3)=(fun i j => ClockScalar.q (x ∘ β) (finRotate (Fintype.card I)).symm i j • (1:N.toStarSubalgebra))
      simpa only [hz] using hqc₂
    · change Φ₀ (P 4)=(fun i j => ClockScalar.B (e ∘ β) i j • (1:N.toStarSubalgebra))
      rw [hB]
      ext i j
      cases i <;> cases j <;>
        simp [ClockScalar.B,ClockScalar.digit,Matrix.diagonal,ite_smul,hβ]
    · change Φ₀ (P 5)=(fun i j => ClockScalar.Z (x ∘ β) (finRotate (Fintype.card I)).symm (e ∘ β) j₀ i j • (1:N.toStarSubalgebra))
      simpa only [hz,he,j₀] using hzc
  let γ := Equiv.sumCongr β β
  let Φ := Φ₀.trans (MatrixFrame.reindexStar γ)
  refine ⟨L,hL,N,Φ,ρ,hN,hn,hρ1,hρtr,hρfaith,?_,?_⟩
  · intro a
    change τ a=1/(2*Fintype.card I:ℂ)*(∑ i, ρ (MatrixFrame.reindexStar γ (Φ₀ a) i i))
    rw [MatrixFrame.reindexStar_diagonal_sum]
    exact htrace a
  · intro a
    change MatrixFrame.reindexStar γ (Φ₀ (P a))=_
    have hc (i j : I ⊕ I) :
        ClockScalar.allSix (x ∘ β) (finRotate (Fintype.card I)).symm (e ∘ β) j₀ a (γ.symm i) (γ.symm j)=
          ClockScalar.allSix x π e i₀ a i j := by
      have h := ClockScalar.allSix_relabel β (finRotate (Fintype.card I)).symm π hβπ x e j₀ a (γ.symm i) (γ.symm j)
      simpa only [γ,j₀,hβ0,Equiv.apply_symm_apply] using h
    exact (congrArg (MatrixFrame.reindexStar γ) (hAll a)).trans (by
      rw [MatrixFrame.reindexStar_scalar_matrix]
      ext i j
      rw [hc])

end SynchronousBinary.ProjectionDifference
