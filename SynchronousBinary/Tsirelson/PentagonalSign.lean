import SynchronousBinary.Tsirelson.PentagonalHessian
import SynchronousBinary.Tsirelson.PentagonalShift

/-! The polarization computed by the interval certificates is the
physical Hessian on the centered spectral projections. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
namespace SynchronousBinary.Tsirelson.AppendixB

open Band
open scoped Matrix
variable {u : Inputs} {c : Edges}

theorem commutes_centerE (hp : (realK u).charpoly.roots = Finset.univ.val.map u.t)
    (i : Fin 5) : realK u * centerE u i = centerE u i * realK u := by
  obtain ⟨f,hf,_⟩ := diagonalize u hp
  unfold centerE
  rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
  congr 1
  apply f.injective
  rw [map_mul,map_mul,hf,map_spectral u f hf,Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext k
  exact mul_comm _ _

theorem polar_eq_physical (hc : u.c = coeffs c)
    (hp : (realK u).charpoly.roots = Finset.univ.val.map u.t) (i j : Fin 5) :
    polar u i j =
      (mPhys 2 c (sim.symm (centerE u i) + sim.symm (centerE u j)) -
       mPhys 2 c (sim.symm (centerE u i) - sim.symm (centerE u j))) / 4 := by
  rw [polar,polarization_eq,←map_add,←map_sub,mPhys_eq hc,mPhys_eq hc]
  all_goals simp only [Matrix.trace_add,Matrix.trace_sub,centered_trace u hp,sub_zero,add_zero,
    mul_add,add_mul,mul_sub,sub_mul,commutes_centerE hp]

def centeredSite (U : Phys) (i : Fin 5) : Phys :=
  U * (Matrix.single i i 1 - (1/5:ℝ) • (1:Phys)) * Uᵀ

def physicalPolar (c : Edges) (U : Phys) (i j : Fin 5) : ℝ :=
  (mPhys 2 c (centeredSite U i + centeredSite U j) -
    mPhys 2 c (centeredSite U i - centeredSite U j)) / 4

theorem ordered_physical (hc : u.c = coeffs c)
    (hp : (realK u).charpoly.roots = Finset.univ.val.map u.t) :
    ∃ U : Phys, Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      Uᵀ * centeredK c * U = Matrix.diagonal (fun i => u.t (order i)) ∧
      physicalPolar c U = polar u := by
  obtain ⟨U,hU,hU',hK,hE⟩ := ordered_basis hc hp
  refine ⟨U,hU,hU',hK,?_⟩
  funext i j
  rw [polar_eq_physical hc hp,physicalPolar,centeredSite,centeredSite,hE,hE]

end SynchronousBinary.Tsirelson.AppendixB
