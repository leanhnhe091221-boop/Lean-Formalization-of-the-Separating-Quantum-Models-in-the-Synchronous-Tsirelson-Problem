import SynchronousBinary.Tsirelson.LocalChartCoords
import SynchronousBinary.Tsirelson.PhysicalRotate
import SynchronousBinary.Tsirelson.ResponseGaugeDeriv

/-! Amplification of the physical tangent map. -/

noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.Dual.Clusters
open scoped ComplexOrder CStarAlgebra
open AppendixB SynchronousBinary.Tsirelson.Physical

variable {V : Type} [CStarAlgebra V] {E : Ix → Ix → V}

open Response Matrix

theorem frame_velocity (p : Block (Fin 5)) (a : Aux) (i : Fin 4) (X : Big (Fin 5) a.A) :
    bracket ((p.frame a.A).T i X + (1/2:ℝ) • (p.frame a.A).C 0 X) ((p.frame a.A).s i) =
      amplify (p.velocity i) X := by
  rw [Frame.C_anchor]
  change bracket (amplify (p.T i) X + (1/2:ℝ) •
    ∑ j, p.w j • amplify (p.U j) (bracket (amplify (p.T j) X) (tensor (p.s j) 1)))
      (tensor (p.s i) 1) = _
  apply slice_ext
  intro φ
  simp only [slice_D,map_add,LinearMap.map_smul_of_tower, map_sum, slice_amplify,p.velocity_apply]

def eigenBlock (U : Mat5) (hU : Uᵀ*U = 1) : Block (Fin 5) := rotateBlock (n:=2) U hU
def eigenTuple (U : Mat5) (i : Fin 4) : Mat5 := Uᵀ * Band.sPhys 2 i * U
def eigenVelocity (U : Mat5) (hU : Uᵀ*U = 1) : Fin 4 → Mat5 →ₗ[ℝ] Mat5 := velR (n:=2) U hU

namespace Coords
variable (d : Coords E)
def vel (v : Fin 4 → Mat5 →ₗ[ℝ] Mat5) (X : V) (i : Fin 4) : V :=
  ∑ a : Ix × Ix, d.pack (entryVelocity v a i) (d.q X a.1 a.2)

lemma vel_eq (U : Mat5) (hU : Uᵀ*U = 1) (X : V) (i : Fin 4) :
    d.q (d.vel (eigenVelocity U hU) X i) =
      amplify ((eigenBlock U hU).velocity i) (d.q X) := by
  have hs (j k : Ix) : cplx (n:=2) (Matrix.single j k 1) = Matrix.single j k 1 := by
    ext r s
    simp [cplx_apply,Matrix.single_apply,apply_ite Complex.ofReal]
  simp only [vel,pack,entryVelocity,eigenVelocity,velR_cplx,hs,map_sum,
    StarAlgEquiv.apply_symm_apply,Fintype.sum_prod_type]
  rfl

lemma vel_bound (U : Mat5) (hU : Uᵀ*U = 1) (X : V) (i : Fin 4) :
    ‖d.vel (eigenVelocity U hU) X i‖ ≤ mass ((eigenBlock U hU).velocity i) * ‖X‖ := by
  rw [← StarAlgEquiv.norm_map d.q (d.vel _ _ _),d.vel_eq,← StarAlgEquiv.norm_map d.q X]
  exact amplify_bound _ _


variable [PartialOrder V] (θ : V →ₚ[ℂ] ℂ) (cyc : ∀ X Y, θ (X*Y) = θ (Y*X))

include cyc


private lemma entry_mul (X : V) (a b : Ix × Ix) (s : Mat5) :
    (θ (d.pack s (d.q X a.1 a.2 * d.q X b.1 b.2))).re =
      s.trace * (θ (units E X a.1 a.2 * units E X b.1 b.2)).re / 5 := by
  rw [d.trace_pack θ cyc,map_mul,d.he,d.he]

lemma vel_pair (v : Fin 4 → Mat5 →ₗ[ℝ] Mat5) (X : V) (i j : Fin 4) :
    (θ (d.vel v X i * d.vel v X j)).re =
      ∑ a : Ix × Ix, ∑ b : Ix × Ix, (entryVelocity v a i * entryVelocity v b j).trace *
        (θ (units E X a.1 a.2 * units E X b.1 b.2)).re / 5 := by
  unfold vel
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum,map_sum,Complex.re_sum,d.pack_mul]
  exact Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => d.entry_mul θ cyc X a b _

lemma vel_triple (v : Fin 4 → Mat5 →ₗ[ℝ] Mat5) (X : V) (i : Fin 4) (s : Mat5) :
    (θ (d.base s * (d.vel v X i * d.vel v X i))).re =
      ∑ a : Ix × Ix, ∑ b : Ix × Ix, (s * (entryVelocity v a i * entryVelocity v b i)).trace *
        (θ (units E X a.1 a.2 * units E X b.1 b.2)).re / 5 := by
  unfold vel base
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum,map_sum,Complex.re_sum,d.pack_mul,one_mul]
  exact Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => d.entry_mul θ cyc X a b _

