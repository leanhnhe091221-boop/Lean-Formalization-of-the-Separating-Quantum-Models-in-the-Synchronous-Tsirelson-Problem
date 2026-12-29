import SynchronousBinary.Tsirelson.GlobalCritical
import SynchronousBinary.Tsirelson.ContrastSection

/-! Transport of the physical stationarity equation to any amplification
of the fixed matrix algebra. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
noncomputable section
namespace SynchronousBinary.Tsirelson.GlobalCritical
open scoped ComplexOrder CStarAlgebra
open Rigid Rigid.LinearRepair TracialGNS TracialUltrapower
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  (τ : B →ₚ[ℂ] ℂ)
open SmoothTrace
open scoped Matrix.Norms.Frobenius
open Matrix
variable {n : ℕ} {F : Site n → Site n → B}

def physical (S : Mat n) : Mat n := (1/2:ℝ) • (1 + S)

def displacement (R : Fin 4 → Mat n) (i : Fin 4) :=
  R i - physical (Band.sPhys n i)

def Data.physicalGrad (D : Data) (R : Fin 4 → Mat n) (i : Fin 4) :=
  (∑ j, R j) - D.z • (1:Mat n) + D.b i • (1:Mat n) +
    (∑ j, D.c i j • R j) + cfc D.g (∑ j, R j)

lemma physical_proj (S : Mat n) (hs : Sᵀ = S) (h : S*S = 1) :
    IsStarProjection (physical S) := by
  have hs' : star S = S := by ext i j; simp only [Matrix.star_apply,star_trivial]; exact congrFun (congrFun hs i) j
  constructor
  · unfold IsIdempotentElem physical
    simp only [smul_mul_assoc,mul_smul_comm,smul_smul,add_mul,mul_add,one_mul,mul_one,h]
    module
  · simp [IsSelfAdjoint,physical,hs']

omit [PartialOrder B] [StarOrderedRing B] in
lemma shifted_eq (hF : Rigid.MatrixUnits F) (R : Fin 4 → Mat n) :
    shifted F (displacement R) = (fun i => ampHom hF (R i)) := by
  funext i
  simp only [shifted,anchor,base,displacement,physical,← ampHom_apply hF,
    map_sub,map_smul,map_add,map_one,add_sub_cancel]

omit [PartialOrder B] [StarOrderedRing B] in
lemma amp_cfc (hF : Rigid.MatrixUnits F) (g : ℝ → ℝ) (X : Mat n)
    (hx : IsSelfAdjoint X) :
    ampHom hF (cfc g X) = cfc g (ampHom hF X) := by
  have hc : Continuous (ampHom hF) := (ampHom hF).toLinearMap.continuous_of_finiteDimensional
  exact StarAlgHomClass.map_cfc (S := ℝ) (ampHom hF) g X
    (X.finite_real_spectrum.continuousOn _) hc hx (hx.map _)

lemma amp_grad (hF : Rigid.MatrixUnits F) (D : Data) (R : Fin 4 → Mat n)
    (hr : ∀ i, IsStarProjection (R i)) (i : Fin 4) :
    ampHom hF (D.physicalGrad R i) = D.grad (fun j => ampHom hF (R j)) i := by
  have hs : IsSelfAdjoint (∑ j, R j) := by
    simp only [IsSelfAdjoint,star_sum,(hr _).isSelfAdjoint.star_eq]
  simp only [Data.physicalGrad,Data.grad,Data.residual,map_add,map_sub,map_smul,map_one,
    amp_cfc hF _ _ hs,map_sum]

def Stable (n : ℕ) (D : Data) (R : Fin 4 → Mat n) (c : ℝ) : Prop :=
  ∀ (B : Type) [CStarAlgebra B] [Nontrivial B] [PartialOrder B] [StarOrderedRing B]
    (τ : B →ₚ[ℂ] ℂ), Repairable τ → ∀ (F : Site n → Site n → B) (hF : Rigid.MatrixUnits F),
    Coercive τ (D.energy τ) (fun i => ampHom hF (R i)) c

theorem physical_stability (n : ℕ) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧
      ∀ D : Data, D.z = 2+2/size n → D.Regular ε → (∀ i, |D.b i| ≤ ε) →
      (∀ t ∈ Interval, |D.g t| ≤ ε) →
      ∀ R : Fin 4 → Mat n, shiftSize (displacement R) ≤ ε →
      (∀ i, IsStarProjection (R i)) →
      (∀ i, Commute (D.physicalGrad R i) (R i)) → Stable n D R c := by
  obtain ⟨ε,c,hε,hc,h⟩ := lemma_12_2_global n
  refine ⟨ε,c,hε,hc,?_⟩
  intro D hz hD hb hg R hy hr he B _ _ _ _ τ ht F hf
  have h' := h _ τ ht F hf D hz hD hb hg _ hy
  rw [shifted_eq hf] at h'
  refine h' (fun i => (hr i).map _) (fun i => ?_)
  rw [← amp_grad hf D R hr i]
  exact (he i).map _

end SynchronousBinary.Tsirelson.GlobalCritical
