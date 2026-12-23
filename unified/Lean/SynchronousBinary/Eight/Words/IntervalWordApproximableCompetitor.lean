import SynchronousBinary.Eight.Words.IntervalWordRawEightComparison
import SynchronousBinary.Eight.Clocks.ClockProjectionPOVMApproximation
import SynchronousBinary.Shared.Traces.DiffuseComplexMomentRealization

/-! Matrix approximability of the actual eight-projection table constructs
a coefficient competitor whose projection block moments are matrix POVM approximable. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace SynchronousBinary.IntervalWord
open MatrixAnalysis HilbertMatrix MatrixSpectral ClockTrace Filter
open scoped ComplexOrder CStarAlgebra

theorem cycle_approximable_eight_competitor {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N₀ : VonNeumannAlgebra H) (ρ : N₀.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hρ : ρ 1=1) (hρtr : ∀ a b, ρ (a*b)=ρ (b*a))
    (g₀ : Matrix (Fin m) (Fin m) N₀.toStarSubalgebra)
    (hg₀ : IsStarProjection g₀) (ht₀ : (∑ j, ρ (g₀ j j))=1)
    (t : ℝ) (ht : 0<t) (hsmall : t<FiniteSpectral.expansionRadius (levels 256 (cycleLevel S p R)))
    (happrox : MatrixApproximable (fun i j =>
      (1/(2*(word m S p R).length:ℂ)*representedTrace (amplificationEquiv N₀) ρ
        (cycleEight hm S p R N₀ g₀ t i*cycleEight hm S p R N₀ g₀ t j)).re)) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K),
      ∃ (N : VonNeumannAlgebra K) (σ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
        (g : Matrix (Fin m) (Fin m) N.toStarSubalgebra),
        σ 1=1 ∧ (∀ a b, σ (a*b)=σ (b*a)) ∧ IsStarProjection g ∧ (∑ j, σ (g j j))=1 ∧
        MatrixPOVMApproximable (fun i j => (σ (star (g i j)*g i j)).re) ∧
        amplifiedQuadratic ρ (scalarDiagonal_hermitian (levels 256 (cycleLevel S p R)))
            (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g₀)-
          amplifiedQuadratic σ (scalarDiagonal_hermitian (levels 256 (cycleLevel S p R)))
            (ClockPartition.compression (cyclePartition hm S p R).label (cycleLevel S p R) g)≤
          cycleComparisonError S p R+cycleRemainderConstant S p R*t := by
  classical
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let U₀ := representedTrace (amplificationEquiv (I := Cycle S p R ⊕ Cycle S p R) N₀) ρ
  have hU₀tr : ∀ a b, U₀ (a*b)=U₀ (b*a) :=
    (representedTrace_properties (amplificationEquiv N₀) ρ hρ hρtr).2
  obtain ⟨dims,hd,M,τ,F,P,hfactor,hdiff,hτ,htr,hfaith,hnormal,hF,hP,hmatch⟩ :=
    matrixApproximable_scaled_projection_diffuse_realization U₀ hU₀tr
      (cycleEight hm S p R N₀ g₀ t) (cycleEight_isProjection hm S p hS R N₀ g₀ hg₀ t)
      (1/(2*(word m S p R).length)) (by
        simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_mul,
          Complex.ofReal_ofNat,Complex.ofReal_natCast,U₀] using happrox)
  have hmom (i j : Fin 8) : τ (P i*P j)=1/(2*(word m S p R).length:ℂ)*
      representedTrace (amplificationEquiv N₀) ρ
        (cycleEight hm S p R N₀ g₀ t i*cycleEight hm S p R N₀ g₀ t j) := by
    simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_mul,
      Complex.ofReal_ofNat,Complex.ofReal_natCast,U₀] using hmatch i j
  obtain ⟨L,hL,N,σ,g,Φ,_,_,hσ,hσtr,_,hg,hgt,hΦ,hbound⟩ :=
    cycle_raw_eight_comparison_coordinates hm S p hS R N₀ ρ hρ hρtr g₀ hg₀ ht₀
      t ht hsmall M hfactor hdiff τ hτ htr hfaith hnormal P hP hmom
  obtain ⟨hb,_,_⟩ := cycle_geometry hm S p hS R
  have hx (i : Cycle S p R) : 0≤cycleLevel S p R i :=
    (by positivity : (0:ℝ)≤1/(2:ℝ)^(7+S.sup id)).trans (hb i).1
  have hw : 0<(word m S p R).length := lt_of_le_of_lt (Nat.zero_le _) (start_lt S p R ⟨0,hm⟩)
  have hdne : (2*(word m S p R).length:ℝ)≠0 := ne_of_gt (mul_pos (by norm_num) (Nat.cast_pos.mpr hw))
  have happ := matrixQuotient_clock_projection_blocks_approximable dims hd (hyperfilter ℕ)
    Nat.hyperfilter_le_atTop τ F hF σ hσtr Φ (2*(word m S p R).length) hdne
    (by simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_natCast] using hΦ)
    (cyclePartition hm S p R).label (cyclePartition hm S p R).surjective
    (cycleLevel S p R) hx (fun i => (hb i).2) g hg hgt
  exact ⟨_,inferInstance,inferInstance,inferInstance,N,σ,g,hσ,hσtr,hg,hgt,happ,hbound⟩

end SynchronousBinary.IntervalWord
