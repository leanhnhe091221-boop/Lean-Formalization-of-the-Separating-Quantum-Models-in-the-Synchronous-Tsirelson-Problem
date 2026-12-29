import SynchronousBinary.Tsirelson.ThresholdLines
import SynchronousBinary.Tsirelson.ThresholdDeform
import SynchronousBinary.Tsirelson.ScalarReduction
import SynchronousBinary.Tsirelson.ThresholdFiveRelease
import SynchronousBinary.Tsirelson.ThresholdFiveFlow
import SynchronousBinary.Tsirelson.WordPositionTransfer
/-! First and second projection reductions on an inverse gap chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
namespace SynchronousBinary.Tsirelson.Threshold
open Filter _root_.SynchronousBinary.Tsirelson.Word
open scoped Topology
namespace Physical

open ScalarTrace
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def pick (ι : Type) : Fin 8 ↪ (Fin 8 ⊕ ι) := ⟨Sum.inl,Sum.inl_injective⟩

def costs (T : GapChart ι) (y : GapVector) := Sum.elim y (T.unused y)

/-- The local deformation used by Proposition 9.1, with the two desired
physical arrays measured in the initial eigenbasis. -/
def ChartRule (T : GapChart ι) : Prop :=
  ∀ y ∈ T.U, Shift.Separated (costs T y) ∧
    ∃ K : ShiftKernel (Option (Fin 8 ⊕ ι)),
      T.M y = eightM K (pick ι) ∧ T.R y = eightR K (pick ι) ∧
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1 →
        Shift.Deformation (costs T y) κ K (Set.range (pick ι))

variable {T : GapChart ι}

lemma ChartRule.symm (h : ChartRule T) (y : GapVector) (hy : y ∈ T.U) :
    (∀ i j, T.M y i j = T.M y j i) ∧ (∀ i j, T.R y i j = T.R y j i) := by
  obtain ⟨_, K, hM, hR, _⟩ := h y hy
  rw [hM,hR]
  obtain ⟨hm,hn,_⟩ := shift_symmetry _ (Shift.polar_symm K)
  have hs {A : Option (Fin 8 ⊕ ι) → Option (Fin 8 ⊕ ι) → ℝ}
      (ha : ∀ i j, A i j = A j i) (i j : Fin 8 ⊕ ι) : cut A i j = cut A j i := by
    rw [cut,cut,ha (some i) (some j),ha (some i) none,ha none (some j)]
    ring
  constructor <;> intro i j <;> by_cases hij : pick ι i = pick ι j
  · simp only [eightM, hij]
  · simp only [eightM,cutX,if_neg hij,if_neg (Ne.symm hij), hs hm (pick ι i) (pick ι j)]
  · simp only [eightR,hij]
  · simp only [eightR,cutY,if_neg hij,if_neg (Ne.symm hij), hs hn (pick ι i) (pick ι j)]

theorem ChartRule.second (h : ChartRule T) : SecondRule T := by
  intro y hy p H hH hp _ _ he hw
  obtain ⟨sep,K,hM,hR,hv⟩ := h y hy
  have hc : ∀ i, 0 < costs T y i := by
    rintro (i|i)
    · exact T.positive y hy i
    · exact T.unused_pos y hy i
  have hp' (i) : 0 < p i := by have := hp i; omega
  have htop (i) : (p i : ℝ) * costs T y (pick ι i) = H := by
    change (p i : ℝ) * y i = H
    rw [he]
    have hz : (p i : ℝ) ≠ 0 := by exact_mod_cast (hp' i).ne'
    field_simp
  have tr (η : ℝ) (hη : 0 < η) (_ : η < 8) : Transfer FaceModel η
      (replaceDiag (fun i => p i * T.M y i i) (T.M y)) (offDiag (T.R y)) := by
    rw [hM,hR]
    exact proposition_9_1_affine hc sep K (pick ι) hv p hp' hH htop (fun w => (hw w).mp) hη
  have hs := h.symm y hy
  exact ⟨_,_,Reduction.E_diag p (T.M y) (T.R y),Reduction.second_transfer p (T.M y) (T.R y)
    face_corners face_amplifications hs.1 hs.2 tr⟩

def Arithmetic (T : GapChart ι) : Prop :=
  ∃ a P, T.Specializes a P ∧ (∀ i, a i ≡ 1 [MOD 210]) ∧ P ≠ 0

theorem ChartRule.lines (h : ChartRule T) (ha : Arithmetic T)
    {x : GapVector} (hx : x ∈ T.U) : Word.Force.Lines (T.R x) := by
  obtain ⟨a,P,hp,hb,hP⟩ := ha
  exact lines_of_chart h.second (fun _ hy => (h.symm _ hy).2) a hb P hP hp hx

theorem goodFive_of_lines {R : Table} (h : Word.Force.Lines R) : GoodFive R :=
  Positions.release_five (C R) (t R) (filler R) (Word.Force.position_transfer h)

end Physical
end SynchronousBinary.Tsirelson.Threshold
