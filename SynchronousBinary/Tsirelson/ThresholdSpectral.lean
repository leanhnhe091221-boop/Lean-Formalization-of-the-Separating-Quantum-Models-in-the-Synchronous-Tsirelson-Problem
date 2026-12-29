import SynchronousBinary.Tsirelson.ThresholdDeform
import SynchronousBinary.Tsirelson.WordRealJet
import SynchronousBinary.Tsirelson.WordBilinear
import SynchronousBinary.Tsirelson.WordGeneratorSpectral
/-! The two physical arrays computed after polarization and elimination, equation (9.6). -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
namespace SynchronousBinary.Tsirelson.Threshold
open Filter _root_.SynchronousBinary.Tsirelson.Word
open scoped Topology
namespace Physical

open Matrix Rigid Word.Rotation
open scoped Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

def realKernel (w : Weights n) (V : Rigid.Mat n) (hV : Vᵀ * V = 1)
    (o : Option I ≃ Site n) (a : Shift.Parameters) :=
  Shift.physicalKernel o (((Generator.generators w).rotate V hV).dK a)

variable (w : Weights n) (V : Rigid.Mat n) (hV : Vᵀ * V = 1)
  (o : Option I ≃ Site n) (a : Shift.Parameters)

lemma realH (i j : Option I) :
    shiftH (Shift.polar (realKernel w V hV o a)) i j =
    H (B w (Generator.T w) a) V (o i) (o j) := by
  simp only [shiftH,Shift.polar,realKernel,generator_kernel_raw]
  rfl

lemma realN {i j : Option I} (h : i ≠ j) :
    shiftN (Shift.polar (realKernel w V hV o a)) i j =
    N (B w (Generator.T w) a) V (o i) (o j) := by
  simp only [shiftN,if_neg h,Shift.polar,realKernel,generator_kernel_raw]
  rfl

lemma realM (e : Fin 8 ↪ I) (i j : Fin 8) :
    eightM (realKernel w V hV o a) e i j =
    M (B w (Generator.T w) a) V (o none) (o (some (e i))) (o (some (e j))) := by
  have hi : some (e i) ≠ (none : Option I) := Option.some_ne_none _
  by_cases hij : i = j
  · subst j
    rw [eightM,cutX,if_pos rfl,cut,cut,realH,realH,realH,realH,realN _ _ _ _ _ hi,
      realN _ _ _ _ _ hi.symm, M, if_pos rfl, N_symm _ _ (o none)]
    simp only [shiftN, if_true]
    ring
  · have he := e.injective.ne hij
    have ho := o.injective.ne (mt Option.some.inj he)
    rw [eightM,cutX,if_neg he,cut,realH,realH,realH,realH,M,if_neg ho,sub_zero]

lemma realR (e : Fin 8 ↪ I) (i j : Fin 8) :
    eightR (realKernel w V hV o a) e i j =
    R (B w (Generator.T w) a) V (o none) (o (some (e i))) (o (some (e j))) := by
  by_cases hij : i = j
  · subst j
    rw [eightR,cutY,if_pos rfl,R,if_pos rfl]
  have he := e.injective.ne hij
  have hu : some (e i) ≠ some (e j) := mt Option.some.inj he
  have ho := o.injective.ne hu
  rw [eightR,cutY,if_neg he,cut,realN _ _ _ _ _ hu,
    realN _ _ _ _ _ (Option.some_ne_none _),
    realN _ _ _ _ _ (Option.some_ne_none _).symm, R, if_neg ho]
  simp [shiftN]

end Physical
end SynchronousBinary.Tsirelson.Threshold
