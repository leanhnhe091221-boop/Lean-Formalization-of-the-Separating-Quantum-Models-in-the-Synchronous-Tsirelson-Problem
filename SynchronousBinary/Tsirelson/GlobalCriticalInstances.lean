import SynchronousBinary.Tsirelson.GlobalCriticalBridge

/-! The matrix and diffuse finite factor instances of Lemma 12.2. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
noncomputable section
namespace SynchronousBinary.Tsirelson.GlobalCritical
open scoped ComplexOrder CStarAlgebra
open Rigid Rigid.LinearRepair TracialGNS TracialUltrapower

open VonNeumannOrder VonNeumannProjection VonNeumannFactor Reduction MatrixAnalysis
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {n : ℕ} {D : Data} {R : Fin 4 → Mat n} {c : ℝ}

theorem Stable.matrix (h : Stable n D R c) (d : ℕ) [NeZero d] (hd : 2*n+1 ∣ d) :
    ∃ (F : Site n → Site n → CMatrix d) (hF : Rigid.MatrixUnits F),
      Coercive (matrixTrace d) (D.energy (matrixTrace d)) (fun i => ampHom hF (R i)) c := by
  obtain ⟨F,hF⟩ := matrix_units n d hd
  exact ⟨F,hF,h _ _ (repairable_matrix d) F hF⟩

theorem Stable.diffuse (h : Stable n D R c)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (hf : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (ht : ∀ a b, τ (a*b) = τ (b*a))
    (ha : ∀ a, τ (star a*a) = 0 → a=0) (hd : Diffuse M)
    (hn : NormalOnProjections M τ) (ho : τ 1 = 1) :
    ∃ (F : Site n → Site n → M.toStarSubalgebra) (hF : Rigid.MatrixUnits F),
      Coercive τ (D.energy τ) (fun i => ampHom hF (R i)) c := by
  have : Nontrivial M.toStarSubalgebra := ⟨0,1,by
    intro he; rw [← he,map_zero] at ho; exact zero_ne_one ho⟩
  obtain ⟨F,hF⟩ := diffuse_units n M hf τ ht ha hd hn ho
  exact ⟨F,hF,h _ _ (repairable_factor M hf τ ht ha) F hF⟩

end SynchronousBinary.Tsirelson.GlobalCritical
