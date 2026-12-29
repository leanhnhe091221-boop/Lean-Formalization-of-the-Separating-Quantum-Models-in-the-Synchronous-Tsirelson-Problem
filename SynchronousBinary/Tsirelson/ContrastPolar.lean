import SynchronousBinary.Tsirelson.ContrastResidual
import SynchronousBinary.Tsirelson.PhysicalRotate
import SynchronousBinary.Tsirelson.PentagonalSign
import SynchronousBinary.Tsirelson.DualShift

/-! Identification of the entries of the analytic chart with the
centered spectral polarization from Appendix B. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Dual.Clusters
open Matrix AppendixB
open Band (sPhys KZero mPhys)
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

private theorem hessian_polar (K : Moments (Fin 4)) (s : Fin 4 → Mat5)
    (L : Mat5) (v w : Fin 4 → Mat5) :
    (hessian K s L v w + hessian K s L w v) / 2 =
      (hessian K s L (v+w) (v+w) - hessian K s L (v-w) (v-w))/4 := by
  simp only [hessian,Pi.add_apply,Pi.sub_apply,mul_add,add_mul,mul_sub,sub_mul,
    trace_add,trace_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

private def singleCenter (i : Fin 5) : Mat5 := Matrix.single i i 1 - (1/5:ℝ) • (1 : Mat5)

private theorem center_symm (i : Fin 5) : (singleCenter i)ᵀ = singleCenter i := by
  simp [singleCenter]

private theorem center_tr (i : Fin 5) : trace (singleCenter i) = 0 := by
  norm_num [singleCenter]

private theorem center_commute (k : Fin 5 → ℝ) (i : Fin 5) :
    diagonal k * singleCenter i = singleCenter i * diagonal k := by
  rw [singleCenter,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
  congr 1
  ext j l
  rw [diagonal_mul,mul_diagonal]
  by_cases h : i = j
  · subst j
    by_cases h : i = l <;> simp [h]
  · simp [h]

private def tangentE (U : Mat5) (hU : Uᵀ * U = 1) (i : Fin 5) :=
  entryVelocity (Physical.velR (n:=2) U hU) (i,i)

private theorem tangentE_sum (U : Mat5) (hU : Uᵀ * U = 1) (i : Fin 5) :
    ∑ k, tangentE U hU i k = singleCenter i := by
  unfold tangentE entryVelocity
  rw [Physical.velR_sum]
  norm_num [singleCenter]

private theorem tangentE_symm (U : Mat5) (hU : Uᵀ * U = 1) (i : Fin 5) (k : Fin 4) :
    (tangentE U hU i k)ᵀ = tangentE U hU i k :=
  Physical.velR_symm (n:=2) U hU _ _ (by simp)

private theorem tangentE_anti (U : Mat5) (hU : Uᵀ * U = 1) (i : Fin 5) (k : Fin 4) :
    Uᵀ * sPhys 2 k * U * tangentE U hU i k +
      tangentE U hU i k * (Uᵀ * sPhys 2 k * U) = 0 :=
  Physical.velR_tangent (n:=2) U hU _ _

theorem KZero_subtractMean (K : Band.Edges) : KZero 2 (subtractMean K) = centeredK K := by
  simp only [KZero,KPhys_sub,centeredK]
  norm_num [Rigid.size]

private theorem hessian_add (K : Band.Edges) (hK : ∀ i j, K i j = K j i)
    (U : Mat5) (hU : Uᵀ * U = 1) (k : Fin 5 → ℝ)
    (hdiag : Uᵀ * centeredK K * U = Matrix.diagonal k) (i j : Fin 5) :
    hessian (subtractMean K) (fun l => Uᵀ * sPhys 2 l * U) (diagonal k)
      (tangentE U hU i + tangentE U hU j) (tangentE U hU i + tangentE U hU j) =
      mPhys 2 K (U * singleCenter i * Uᵀ + U * singleCenter j * Uᵀ) := by
  have hL : diagonal k = Uᵀ * KZero 2 (subtractMean K) * U := by rw [KZero_subtractMean,hdiag]
  rw [← add_mul,← mul_add,← mPhys_sub K]
  apply hessian_eq_mPhys _ (subtractMean_symm hK) U hU _ hL (mean_sub K)
  · rw [transpose_add,center_symm,center_symm]
  · simp [center_tr]
  · rw [mul_add,add_mul,center_commute,center_commute]
  · intro l
    rw [Pi.add_apply,transpose_add,tangentE_symm,tangentE_symm]
  · intro l
    rw [Pi.add_apply,mul_add,add_mul]
    have h₁ := tangentE_anti U hU i l
    have h₂ := tangentE_anti U hU j l
    linear_combination (norm := noncomm_ring) h₁ + h₂
  · simp only [Pi.add_apply,Finset.sum_add_distrib,tangentE_sum]

private theorem hessian_sub (K : Band.Edges) (hK : ∀ i j, K i j = K j i)
    (U : Mat5) (hU : Uᵀ * U = 1) (k : Fin 5 → ℝ)
    (hdiag : Uᵀ * centeredK K * U = Matrix.diagonal k) (i j : Fin 5) :
    hessian (subtractMean K) (fun l => Uᵀ * sPhys 2 l * U) (diagonal k)
      (tangentE U hU i - tangentE U hU j) (tangentE U hU i - tangentE U hU j) =
      mPhys 2 K (U * singleCenter i * Uᵀ - U * singleCenter j * Uᵀ) := by
  have hL : diagonal k = Uᵀ * KZero 2 (subtractMean K) * U := by rw [KZero_subtractMean,hdiag]
  rw [← sub_mul,← mul_sub,← mPhys_sub K]
  apply hessian_eq_mPhys _ (subtractMean_symm hK) U hU _ hL (mean_sub K)
  · rw [transpose_sub,center_symm,center_symm]
  · simp [center_tr]
  · rw [mul_sub,sub_mul,center_commute,center_commute]
  · intro l
    rw [Pi.sub_apply,transpose_sub,tangentE_symm,tangentE_symm]
  · intro l
    rw [Pi.sub_apply,mul_sub,sub_mul]
    have h₁ := tangentE_anti U hU i l
    have h₂ := tangentE_anti U hU j l
    linear_combination (norm := noncomm_ring) h₁ - h₂
  · simp only [Pi.sub_apply,Finset.sum_sub_distrib,tangentE_sum]

/-- The diagonal of the analytic chart in the chosen eigenbasis agrees
entrywise with the polarization used in the five interval certificates. -/
theorem chartForm_subtractMean (K : Band.Edges) (u : AppendixB.Inputs)
    (hc : u.c = AppendixB.coeffs K)
    (hp : (realK u).charpoly.roots = Finset.univ.val.map u.t)
    (hK : ∀ i j, K i j = K j i)
    (U : Phys) (hU : Uᵀ * U = 1) (_hU' : U * Uᵀ = 1)
    (hdiag : Uᵀ * centeredK K * U = Matrix.diagonal (fun i => u.t (order i)))
    (hE : ∀ i, U * (Matrix.single i i 1 - (1/5:ℝ) • (1:Phys)) * Uᵀ = sim.symm (centerE u i)) :
    ∀ i j, chartForm (subtractMean K) (fun l => Uᵀ * sPhys 2 l * U)
      (diagonal (fun l => u.t (order l))) (Physical.velR (n:=2) U hU) (i,i) (j,j) =
      polar u i j := by
  intro i j
  rw [polar_eq_physical hc hp,chartForm]
  change (hessian _ _ _ (tangentE U hU i) (tangentE U hU j) +
    hessian _ _ _ (tangentE U hU j) (tangentE U hU i)) / 2 = _
  rw [hessian_polar,hessian_add K hK U hU _ hdiag,hessian_sub K hK U hU _ hdiag]
  simp only [singleCenter,hE]

/-- Assembly of the spectral calculation with a physical chart. -/
theorem shifted_identification_of_charts (K : Band.Edges) (hK : ∀ i j, K i j = K j i)
    (hcharts : ∀ (A : Moments (Fin 4)), (∀ i j, A i j = A j i) →
      ∀ (p : Rank) (κ : Ix → ℝ) (U : Mat5) (hU : Uᵀ * U = 1),
      (∀ i, Commute (chartResidual A (fun j => Uᵀ * sPhys 2 j * U)
        (diagonal (fun l => κ (p l))) i) (Uᵀ * sPhys 2 i * U)) →
        Charts A p κ (chartForm A (fun j => Uᵀ * sPhys 2 j * U)
          (diagonal (fun l => κ (p l))) (Physical.velR (n:=2) U hU))) :
    ShiftedChartIdentification K := by
  intro u hc _ hp _
  have he : u.c = AppendixB.coeffs K := hc
  obtain ⟨U,hU,hU',hdiag,hE⟩ := ordered_basis he hp
  have hL : diagonal (fun i => u.t (order i)) = Uᵀ * KZero 2 (subtractMean K) * U := by
    rw [KZero_subtractMean,hdiag]
  have hs := residual_commute (subtractMean K) (subtractMean_symm hK) U hU _ hL
  exact ⟨_,chartForm_subtractMean K u he hp hK U hU hU' hdiag hE,
    hcharts _ (subtractMean_symm hK) spectralRank u.t U hU hs⟩

end SynchronousBinary.Tsirelson.Dual.Clusters
