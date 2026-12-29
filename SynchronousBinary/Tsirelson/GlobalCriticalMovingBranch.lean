import SynchronousBinary.Tsirelson.GlobalCriticalSection
import SynchronousBinary.Tsirelson.ResponseMoving

/-! Lemma 12.2 for the smooth grid perturbation: the actual analytic
branch solves the commutator equations in every amplification. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
noncomputable section
namespace SynchronousBinary.Tsirelson.GlobalCritical
open scoped ComplexOrder CStarAlgebra
open Rigid Rigid.LinearRepair TracialGNS TracialUltrapower

open SmoothTrace Response.Phys Filter Topology Matrix
open scoped Matrix.Norms.Frobenius
variable {n : ℕ} {L : Fin 4 → V (2*n+1) → Mat n}

lemma gradient_anchor {d : ℕ} (z β μ κ a : ℝ) (x : V d) :
    cfc (gradient κ μ β a) (SmoothTrace.anchor z x) =
      (-κ) • spectralGradient z β μ x + a • 1 := by
  unfold gradient spectralGradient
  rw [cfc_add_const a (fun t => -κ * G μ β t) _
    ((SmoothTrace.anchor z x).finite_real_spectrum.continuousOn _) (anchor_selfadjoint _ _),
    cfc_const_mul _ _ _ ((SmoothTrace.anchor z x).finite_real_spectrum.continuousOn _),
    Algebra.algebraMap_eq_smul_one]

lemma spectral_gradient_commute {d : ℕ} (z β μ κ : ℝ) (x : V d) :
    let H := (-κ) • spectralGradient z β μ x
    Hᵀ = H ∧ Commute H x.val := by
  have h : Commute (SmoothTrace.anchor z x) x.val := by
    simp only [Commute,SemiconjBy,SmoothTrace.anchor,mul_add,add_mul,smul_mul_assoc,
      mul_smul_comm,one_mul,mul_one]
  refine ⟨?_, (h.cfc_real (G μ β)).smul_left _⟩
  have hs : IsSelfAdjoint (spectralGradient z β μ x) := IsSelfAdjoint.cfc
  rw [←Matrix.isHermitian_iff_isSelfAdjoint,Matrix.IsHermitian,
    Matrix.conjTranspose_eq_transpose_of_trivial] at hs
  rw [Matrix.transpose_smul,hs]

theorem solved_commute (h : Section n L) :
    ∀ᶠ x in 𝓝 (0 : V (2*n+1)), ∀ (b : Fin 4 → ℝ) (C : Moments (Fin 4)) (κ μ β a : ℝ),
      (∀ i j, C i j = C j i) →
      equation L (2+2/size n) β ((C,κ,μ),x) = 0 →
      ∀ i, Commute ((smooth n b C κ μ β a).physicalGrad (projection L x) i)
        (projection L x i) := by
  filter_upwards [h.commute_at_anchor,h.he] with x hc' he
  intro b C κ μ β a hs hsol i
  let z := 2+2/size n
  have heq : ∑ j, projection L x j = SmoothTrace.anchor z x := by
    rw [projection_sum he.2,SmoothTrace.anchor,Band.bPhys]
    dsimp [z]
    rw [show (4:ℝ)/size n/2 = 2/size n by ring]
  have hg := spectral_gradient_commute z β μ κ x
  have hcom := hc' C hs _ hg.1 hg.2 hsol z b i
  have ht : cfc (gradient κ μ β a) (∑ j, projection L x j) =
      (-κ) • spectralGradient z β μ x + a • 1 := by rw [heq,gradient_anchor]
  dsimp only [Data.physicalGrad,smooth]
  rw [ht,←add_assoc]
  exact hcom.add_left ((Commute.one_left _).smul_left _)

theorem solved_stability (h : Section n L) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧
      ∀ᶠ x in 𝓝 (0 : V (2*n+1)), ∀ (b : Fin 4 → ℝ) (C : Moments (Fin 4)) (κ μ β a : ℝ),
        (∀ i j, C i j = C j i) → (∀ i j, |C i j| ≤ ε) → (∀ i, |b i| ≤ ε) →
        μ ∈ Set.Icc 0 1 → β ∈ Set.Ioc 0 (1/32:ℝ) → 6*|κ| + |a| ≤ ε →
        equation L (2+2/size n) β ((C,κ,μ),x) = 0 →
        Stable n (smooth n b C κ μ β a) (projection L x) c := by
  obtain ⟨ε,c,hε,hc,H⟩ := smooth_stability h
  refine ⟨ε,c,hε,hc,?_⟩
  filter_upwards [H,solved_commute h] with x hx hc'
  intro b C κ μ β a hs hC hb hm hβ hk hsol
  exact hx b C κ μ β a hs hC hb hm hβ hk (hc' b C κ μ β a hs hsol)

end SynchronousBinary.Tsirelson.GlobalCritical
