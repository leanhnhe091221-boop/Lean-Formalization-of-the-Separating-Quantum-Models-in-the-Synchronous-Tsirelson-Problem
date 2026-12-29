import SynchronousBinary.Tsirelson.ContrastField
import SynchronousBinary.Tsirelson.LocalChartForm

/-! Compatibility of the real Hessian of §16.3 with the chain formula.
All tests can be evaluated after an orthogonal change of basis. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Dual.Clusters
open Matrix
open Band (sPhys KZero)
set_option maxHeartbeats 1400000

private def turn (U X : Mat5) : Mat5 := Uᵀ * X * U

private theorem turn_mul {U : Mat5} (hu : Uᵀ * U = 1) (X Y : Mat5) :
    turn U (X * Y) = turn U X * turn U Y := by
  have hr : U * Uᵀ = 1 := mul_eq_one_comm.mp hu
  unfold turn
  simp only [← mul_assoc]
  rw [mul_assoc _ U Uᵀ,hr,mul_one]

private theorem turn_inv {U : Mat5} (hu : Uᵀ * U = 1) (X : Mat5) :
    turn Uᵀ (turn U X) = X := by
  have hr : U * Uᵀ = 1 := mul_eq_one_comm.mp hu
  unfold turn
  rw [transpose_transpose,← mul_assoc,← mul_assoc,hr,one_mul,mul_assoc,hr,mul_one]

private theorem turn_trace {U : Mat5} (hu : Uᵀ * U = 1) (X : Mat5) :
    trace (turn U X) = trace X := by
  rw [turn,trace_mul_cycle,mul_eq_one_comm.mp hu,one_mul]

private theorem turn_chart (U : Mat5) (K : Moments (Fin 4)) (s : Fin 4 → Mat5)
    (L : Mat5) (i : Fin 4) :
    turn U (chartResidual K s L i) =
      chartResidual K (fun j => turn U (s j)) (turn U L) i := by
  simp only [turn,chartResidual,mul_sub,sub_mul,Finset.mul_sum,Finset.sum_mul,
    mul_smul_comm,smul_mul_assoc]

theorem residual_commute (K : Moments (Fin 4)) (hK : ∀ i j, K i j = K j i)
    (U : Mat5) (hU : Uᵀ * U = 1) (L : Mat5) (hL : L = Uᵀ * KZero 2 K * U) :
    ∀ i, Commute (chartResidual K (fun j => Uᵀ * sPhys 2 j * U) L i) (Uᵀ * sPhys 2 i * U) := by
  intro i
  subst L
  change chartResidual K (fun j => turn U (sPhys 2 j)) (turn U (KZero 2 K)) i *
      turn U (sPhys 2 i) = turn U (sPhys 2 i) *
      chartResidual K (fun j => turn U (sPhys 2 j)) (turn U (KZero 2 K)) i
  rw [← turn_chart,← turn_mul hU,← turn_mul hU]
  exact congrArg (turn U) (Band.Contrast.phys_commute K hK 2 i).eq

private theorem hessian_turn (K : Moments (Fin 4)) (s : Fin 4 → Mat5)
    (L U : Mat5) (hU : Uᵀ * U = 1) (v : Fin 4 → Mat5) :
    hessian K (fun i => turn U (s i)) (turn U L)
      (fun i => turn U (v i)) (fun i => turn U (v i)) = hessian K s L v v := by
  simp only [hessian,← turn_chart,← turn_mul hU,turn_trace hU]

theorem hessian_eq_mPhys (K : Moments (Fin 4)) (hK : ∀ i j, K i j = K j i)
    (U : Mat5) (hU : Uᵀ * U = 1) (L : Mat5) (hL : L = Uᵀ * KZero 2 K * U)
    (hmean : Band.meanCross K = 0) (X : Mat5) (hs : Xᵀ = X) (ht : trace X = 0)
    (hk : L * X = X * L) (v : Fin 4 → Mat5) (hv : ∀ i, (v i)ᵀ = v i)
    (ha : ∀ i, Uᵀ * sPhys 2 i * U * v i + v i * (Uᵀ * sPhys 2 i * U) = 0)
    (hx : ∑ i, v i = X) :
    hessian K (fun i => Uᵀ * sPhys 2 i * U) L v v = Band.mPhys 2 K (U * X * Uᵀ) := by
  have hu : (Uᵀ)ᵀ * Uᵀ = 1 := by rw [transpose_transpose,mul_eq_one_comm.mp hU]
  let w := fun i => turn Uᵀ (v i)
  have hw i : (w i)ᵀ = w i := by simp [w,turn,hv,mul_assoc]
  have hx' : ∑ i, w i = turn Uᵀ X := by
    simp only [w,turn,← Finset.sum_mul,← Finset.mul_sum,hx]
  have hs' : (turn Uᵀ X)ᵀ = turn Uᵀ X := by simp [turn,hs,mul_assoc]
  have ht' : trace (turn Uᵀ X) = 0 := (turn_trace hu X).trans ht
  have hl : turn Uᵀ L = KZero 2 K := by
    rw [hL]
    exact turn_inv hU _
  have hk' : KZero 2 K * turn Uᵀ X = turn Uᵀ X * KZero 2 K := by
    rw [← hl,← turn_mul hu,← turn_mul hu,hk]
  have ha' (i) : Band.Contrast.anti (sPhys 2 i) (w i) = 0 := by
    have h0 : turn U (sPhys 2 i) * v i + v i * turn U (sPhys 2 i) = 0 := ha i
    have he := congrArg (turn Uᵀ) h0
    have hadd (A B) : turn Uᵀ (A + B) = turn Uᵀ A + turn Uᵀ B := by
      simp [turn,mul_add,add_mul]
    rw [hadd,turn_mul hu,turn_mul hu,turn_inv hU] at he
    exact he.trans (by simp [turn])
  have hh := Band.Contrast.phys_hessian (n:=2) K hK (turn Uᵀ X) hs' ht' hk' w hw ha' hx'
  rw [hmean,zero_mul,add_zero] at hh
  rw [← hessian_turn K _ L Uᵀ hu v,hl]
  change hessian K (fun i => turn Uᵀ (turn U (sPhys 2 i))) _ _ _ = _
  simp only [turn_inv hU]
  rw [show U * X * Uᵀ = turn Uᵀ X by simp [turn]]
  exact hh

end SynchronousBinary.Tsirelson.Dual.Clusters
