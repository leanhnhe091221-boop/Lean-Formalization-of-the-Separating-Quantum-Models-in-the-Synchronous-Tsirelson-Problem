import SynchronousBinary.Tsirelson.Restricted
import SynchronousBinary.Tsirelson.LocalCycleAmplify
import SynchronousBinary.Tsirelson.CentralCutBlock

/-! Nested matrix amplifications in the restricted model of §4.2. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000

namespace SynchronousBinary.Tsirelson.Restricted.Space
open Amplify CentralCut LocalCycle
open scoped ComplexOrder

variable (X : Space) (k : ℕ) (hk : 0 < k) (l : ℕ) (hl : 0 < l)

private theorem tr_repack (X : Space) (k l : ℕ)
    (Y : Matrix (Fin l × Fin k) (Fin l × Fin k) X.Alg) :
    (∑ i, X.tr (repack X.Alg l k Y i i)) / ((l*k : ℕ) : ℂ) =
      LocalCycle.tr X.tr.toLinearMap (Fin l × Fin k) Y := by
  rw [←map_sum]
  change X.tr (repack X.Alg l k Y).trace / _ = _
  rw [repack_trace,tr_apply,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  unfold Matrix.trace Matrix.diag
  rw [map_sum]
  rfl

theorem flatten_amp :
    ∃ F : ((X.amp k hk).amp l hl).Alg →⋆ₐ[ℂ] (X.amp (l*k) (Nat.mul_pos hl hk)).Alg,
      ∀ a, (X.amp (l*k) (Nat.mul_pos hl hk)).tr (F a) = ((X.amp k hk).amp l hl).tr a := by
  let U := (X.amp k hk).matrixEquiv l hl
  let V := X.matrixEquiv k hk
  let W := X.matrixEquiv (l*k) (Nat.mul_pos hl hk)
  let D := (onEntries (k := l) V.symm.toStarAlgHom).comp U.symm.toStarAlgHom
  let R := repack X.Alg l k
  let L := LocalCycle.flatten (A := X.Alg) (Fin l) (Fin k)
  let F := W.toStarAlgHom.comp (R.toStarAlgHom.comp (L.toStarAlgHom.comp D))
  refine ⟨F,fun a => ?_⟩
  obtain ⟨B,rfl⟩ := U.surjective a
  change (X.amp (l*k) _).tr (W (R (L (D (U B))))) = ((X.amp k hk).amp l hl).tr (U B)
  unfold W R L U
  rw [matrix_trace,matrix_trace,tr_repack,tr_flatten,tr_apply,Fintype.card_fin]
  refine congrArg (· / (l : ℂ)) (Finset.sum_congr rfl fun i _ => ?_)
  change LocalCycle.tr X.tr.toLinearMap (Fin k) (V.symm (U.symm (U B) i i)) = _
  rw [U.symm_apply_apply]
  have ht := X.matrix_trace k hk (V.symm (B i i))
  change (X.amp k hk).tr (V (V.symm (B i i))) = _ at ht
  rw [V.apply_symm_apply] at ht
  rw [tr_apply,Fintype.card_fin,ht]
  rfl

theorem amp_test {m : ℕ} (ha : AmplificationTest X.tr m) :
    AmplificationTest (X.amp k hk).tr m := by
  rw [test_iff]
  intro l hl
  obtain ⟨F,hF⟩ := X.flatten_amp k hk l hl
  exact ((X.test_iff m).mp ha (l*k) (Nat.mul_pos hl hk)).of_map F hF

end SynchronousBinary.Tsirelson.Restricted.Space

