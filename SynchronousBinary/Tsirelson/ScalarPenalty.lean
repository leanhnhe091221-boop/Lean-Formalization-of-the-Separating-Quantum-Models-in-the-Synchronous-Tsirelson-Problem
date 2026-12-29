import SynchronousBinary.Tsirelson.ScalarTransfer
import SynchronousBinary.Tsirelson.WordShiftFace

/-! ## Restricting transfer to a linear minimizing face -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace
open _root_.SynchronousBinary.Tsirelson.Word
open Six.Front.DoubleLimit (U flatU flatU_atTop)
open Finset
set_option synthInstance.maxHeartbeats 180000
variable {I J : Type} [Fintype I] [Fintype J] {C : Model → Prop}

open Filter
open scoped Topology
variable {c : I → ℝ} {H η r : ℝ}
  [Fintype (Lower c H)] [Fintype (TopWord c H)]

lemma penalized_score (N : Model) (P : Matrix (Option I) (Option I) N.A)
    (M R : Option I → Option I → ℝ) (f : Option I → ℝ) (c : I → ℝ) (t : ℝ) :
    blockScore N.real P M R (fun i => f i + 2/t * withRoot 0 c i) =
      blockScore N.real P M R f + 2/t * costTrace N c P := by
  have h : costTrace N c P =
      ∑ i, withRoot 0 c i * N.real (P i i) := by
    rw [Fintype.sum_option]
    simp only [withRoot,Option.elim_none,Option.elim_some,zero_mul,zero_add,costTrace]
  rw [h]
  simp only [blockScore,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

variable [DecidableEq I]
theorem Transfer.face_minimum {M R : Option I → Option I → ℝ}
    (tr : Transfer C (1-r) M R) (hc : ∀ i, 0 < c i) (hH : 0 < H) (hη : 0 < η)
    (hr : r * (Fintype.card (Lower c H) + η) = 1) (rp : 0 < r)
    {N : Model} (hn : C N) (P : Matrix (Option I) (Option I) N.A)
    (hp : Solution N (1-r) P) (eq : costTrace N c P = target c H η r)
    (f : Option I → ℝ) :
    ∃ (D : MatrixState flatU) (G : Frame c H η D.A), D.real G.e = r ∧ G.p = 1 ∧
      blockScore D.real (G.P r) M R f ≤ blockScore N.real P M R f := by
  let t := fun n : ℕ => 1 / ((n:ℝ)+1)
  have ht : Tendsto t (U : Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  have tp (n) : 0 < t n := by unfold t; positivity
  choose D Q q le using fun n => tr N hn P hp (fun i => f i + 2 / t n * withRoot 0 c i)
  obtain ⟨T,hT,st,h₁,h₂⟩ := Shift.projection_limit D Q (fun n => (q n).1) (fun n => (q n).2)
  let L := Shift.limit D
  have low (n) : target c H η r ≤ costTrace (ofMatrix (D n)) c (Q n) :=
    (projection_bound (D n).M (D n).factor (D n).τ (D n).unit (D n).tr (D n).faithful
      c hc H η r hH hr rp _ (q n).1 (q n).2).1
  have lim₁ : Tendsto (fun n => costTrace (ofMatrix (D n)) c (Q n)) (U : Filter ℕ)
      (𝓝 (costTrace (ofMatrix L) c T)) :=
    tendsto_finsetSum _ fun i _ => (h₁ (some i) (some i)).const_mul (c i)
  have lim₂ : Tendsto (fun n => blockScore (D n).real (Q n) M R f) (U : Filter ℕ)
      (𝓝 (blockScore L.real T M R f)) := by
    unfold blockScore
    exact tendsto_finsetSum _ fun i _ => ((h₁ i i).const_mul (f i)).add
      (tendsto_finsetSum _ fun j _ =>
        ((h₂ i i j j).const_mul (M i j)).add ((h₂ i j j i).const_mul (R i j)))
  obtain ⟨exact_cost,better⟩ := two_scale_limit (b:=blockScore N.real P M R f)
    (ε:=fun _ => 0) ht (Eventually.of_forall tp) lim₁ lim₂ tendsto_const_nhds
    (Eventually.of_forall low) (Eventually.of_forall fun n => by
      have h : blockScore (ofMatrix (D n)).real (Q n) M R
        (fun i => f i + 2 / t n * withRoot 0 c i) ≤ _ := le n
      rw [penalized_score,penalized_score,eq] at h
      have b := mul_le_mul_of_nonneg_left h (tp n).le
      rw [mul_add,mul_add,← mul_assoc (t n) (2 / t n),mul_div_cancel₀ _ (tp n).ne',
        ← mul_assoc (t n) (2 / t n),mul_div_cancel₀ _ (tp n).ne'] at b
      change 2 * (_ - _) + t n * blockScore (ofMatrix (D n)).real _ _ _ _ ≤ _
      linarith only [b])
  obtain ⟨G,gp,ge,g⟩ := extract_projection L.M L.factor L.τ L.unit L.tr L.faithful c hc H η r
    hH hη hr rp T hT st exact_cost
  exact ⟨L,G,ge,gp,by rw [g]; exact better⟩

end SynchronousBinary.Tsirelson.ScalarTrace
