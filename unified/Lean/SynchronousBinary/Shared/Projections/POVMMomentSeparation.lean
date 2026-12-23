import SynchronousBinary.Shared.Projections.POVMMomentConvexity
import SynchronousBinary.Matrix.Spectral.MatrixMomentObjective
import Mathlib.Analysis.LocallyConvex.Separation

/-! A real symmetric, attained strict separator from the actual matrix POVM moment closure. -/
noncomputable section
namespace SynchronousBinary
open MatrixAnalysis
open scoped MatrixOrder ComplexOrder
variable {I : Type*} [Fintype I]

lemma matrixPOVMApproximable_nonempty [Nonempty I] :
    Set.Nonempty {m : Moments I | MatrixPOVMApproximable m} := by
  classical
  let i₀ : I := Classical.choice ‹Nonempty I›
  let A : I → Matrix (Fin 1) (Fin 1) ℂ := fun i => if i=i₀ then 1 else 0
  refine ⟨matrixMoments A,subset_closure ⟨1,by norm_num,A,?_,?_,rfl⟩⟩
  · intro i
    dsimp [A]
    split_ifs <;> positivity
  · simp [A]

lemma linear_functional_povmObjective (f : Moments I →L[ℝ] ℝ) :
    ∃ c : I → I → ℝ, ∀ m : Moments I, f m=momentObjective c m := by
  classical
  let E (i j : I) : Moments I := Pi.single i (Pi.single j 1)
  refine ⟨fun i j => f (E i j),fun m => ?_⟩
  have hm : m=∑ i, ∑ j, m i j • E i j := by
    ext i j
    simp only [E,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    simp [ite_apply,Pi.single_apply,mul_ite]
  conv_lhs => rw [hm]
  simp only [map_sum,map_smul,smul_eq_mul,momentObjective,mul_comm]

lemma momentObjective_symmetrize (c : I → I → ℝ) (m : Moments I)
    (hm : ∀ i j, m i j=m j i) :
    momentObjective (fun i j => (c i j+c j i)/2) m=momentObjective c m := by
  have hs : (∑ i, ∑ j, c j i*m i j)=(∑ i, ∑ j, c i j*m i j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hm j i]
  simp only [momentObjective,add_div,add_mul,div_mul_eq_mul_div,
    Finset.sum_add_distrib,← Finset.sum_div]
  rw [hs]
  ring

theorem exists_symmetric_povm_separator [Nonempty I] (m : Moments I)
    (hm : ∀ i j, m i j=m j i) (hnot : ¬ MatrixPOVMApproximable m) :
    ∃ (Q : I → I → ℝ) (β Δ : ℝ), (∀ i j, Q i j=Q j i) ∧ 0<Δ ∧
      momentObjective Q m=β+Δ ∧
      (∀ x : Moments I, MatrixPOVMApproximable x → momentObjective Q x ≤ β) ∧
      (∃ x : Moments I, MatrixPOVMApproximable x ∧ momentObjective Q x=β) ∧
      sSup (momentObjective Q '' {x : Moments I | MatrixPOVMApproximable x})=β := by
  obtain ⟨f,r,hr,hsep⟩ := geometric_hahn_banach_closed_point
    (matrixPOVMApproximable_convex (ι := I)) isClosed_closure hnot
  obtain ⟨c,hc⟩ := linear_functional_povmObjective f
  let Q := fun i j => (c i j+c j i)/2
  have hQ (x : Moments I) (hx : ∀ i j, x i j=x j i) : momentObjective Q x=f x :=
    (momentObjective_symmetrize c x hx).trans (hc x).symm
  obtain ⟨x,hx,hmax⟩ := matrixPOVMApproximable_isCompact.exists_isMaxOn
    matrixPOVMApproximable_nonempty f.continuous.continuousOn
  have hfx : f x<f m := (hr x hx).trans hsep
  have hle (y : Moments I) (hy : MatrixPOVMApproximable y) : momentObjective Q y ≤ f x := by
    rw [hQ y (matrixPOVMApproximable_symmetric hy)]
    exact hmax hy
  have he : momentObjective Q x=f x := hQ x (matrixPOVMApproximable_symmetric hx)
  refine ⟨Q,f x,f m-f x,?_,sub_pos.mpr hfx,?_,hle,⟨x,hx,he⟩,?_⟩
  · intro i j
    dsimp [Q]
    ring
  · rw [hQ m hm]
    ring
  · apply IsGreatest.csSup_eq
    exact ⟨⟨x,hx,he⟩,by rintro _ ⟨y,hy,rfl⟩; exact hle y hy⟩

end SynchronousBinary
