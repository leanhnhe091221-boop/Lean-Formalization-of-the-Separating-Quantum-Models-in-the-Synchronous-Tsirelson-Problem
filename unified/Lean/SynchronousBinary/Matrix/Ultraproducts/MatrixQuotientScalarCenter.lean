import SynchronousBinary.Matrix.Ultraproducts.MatrixInternalCenters
import Mathlib.Data.Matrix.Basis

/-! Full matrix algebras have scalar center, and the dimension-independent
commutator bound forces the same property in their actual tracial quotient. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open Filter
open scoped Topology

theorem matrix_central_eq_trace {d : ℕ} [NeZero d] (X : CMatrix d)
    (hX : ∀ Y : CMatrix d, Commute X Y) : X=normalizedTrace X • (1 : CMatrix d) := by
  obtain ⟨c,hc⟩ := Matrix.mem_range_scalar_of_commute_single (fun i j _ => (hX (Matrix.single i j 1)).symm)
  have he : X=c • (1 : CMatrix d) := by
    rw [← hc]
    ext i j
    simp [Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.one_apply]
  rw [he,normalizedTrace_smul,normalizedTrace_one,mul_one]

theorem matrixQuotient_center_scalar {ι : Type*} (dims : ι → ℕ) (hd : ∀ i, 0 < dims i)
    (U : Ultrafilter ι) (x : MatrixTracialQuotient dims (U : Filter ι))
    (hx : ∀ y, Commute x y) : x=matrixUltratrace dims hd U x • 1 := by
  obtain ⟨A,rfl⟩ := matrixQuotientMk_surjective dims (U : Filter ι) x
  let S (i : ι) : StarSubalgebra ℂ (CMatrix (dims i)) := ⊤
  let B := matrixSequenceExpectation dims (fun i => starSubalgebraCenter (S i)) hd A
  have hAB := matrixInternal_center_distance_tendsto dims S hd (U : Filter ι) A
    (fun _ => trivial) (fun C _ => (hx (matrixQuotientMk dims (U : Filter ι) C)).symm)
  have heAB : matrixQuotientMk dims (U : Filter ι) A=matrixQuotientMk dims (U : Filter ι) B :=
    (matrixQuotientMk_eq_iff dims (U : Filter ι) A B).mpr hAB
  have hB (i : ι) : B.val i=normalizedTrace (A.val i) • (1 : CMatrix (dims i)) := by
    let : NeZero (dims i) := ⟨Nat.ne_of_gt (hd i)⟩
    have hb := (mem_starSubalgebraCenter_iff (S i) (B.val i)).mp
      (matrixSequenceExpectation_mem dims (fun i => starSubalgebraCenter (S i)) hd A i)
    have he := matrix_central_eq_trace (B.val i) (fun Y => (hb.2 Y (by trivial)).symm)
    rw [matrixSequenceExpectation_trace dims (fun i => starSubalgebraCenter (S i)) hd A i] at he
    exact he
  let c := matrixSequenceUltratrace dims U A
  have ht : Tendsto (fun i => ‖normalizedTrace (A.val i)-c‖) (U : Filter ι) (𝓝 0) := by
    simpa only [c,sub_self,norm_zero] using ((matrixSequenceUltratrace_tendsto dims hd U A).sub_const c).norm
  have heBc : matrixQuotientMk dims (U : Filter ι) B=
      matrixQuotientMk dims (U : Filter ι) (c • (1 : BoundedMatrixSequence dims)) := by
    apply (matrixQuotientMk_eq_iff dims (U : Filter ι) B _).mpr
    have he (i : ι) : hsNorm (B.val i-(c • (1 : BoundedMatrixSequence dims)).val i)=
        ‖normalizedTrace (A.val i)-c‖ := by
      let : NeZero (dims i) := ⟨Nat.ne_of_gt (hd i)⟩
      change hsNorm (B.val i-c • (1 : CMatrix (dims i)))=_
      rw [hB,← sub_smul,hsNorm_smul,hsNorm_one,mul_one]
    simpa only [he] using ht
  rw [matrixUltratrace_mk]
  refine heAB.trans (heBc.trans ?_)
  exact (map_smul (matrixQuotientStarAlgHom dims (U : Filter ι)) c 1).trans
    (congrArg (c • ·) (map_one (matrixQuotientStarAlgHom dims (U : Filter ι))))

end SynchronousBinary.MatrixAnalysis
