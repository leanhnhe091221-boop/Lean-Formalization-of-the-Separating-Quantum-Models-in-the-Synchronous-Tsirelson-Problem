import SynchronousBinary.Tsirelson.EmbeddingJacobian

/-! Proposition 9.1 in the coordinates of the given field, with the
ordered sum over the off-diagonal entries displayed as in (9.7).
Neither the source nor the parameters require a genericity assumption. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Threshold.Physical
open Filter Topology _root_.SynchronousBinary.Tsirelson.Word
open Matrix Rigid AppendixA ScalarTrace
open scoped Matrix.Norms.L2Operator Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n : ℕ} {x : GapVector} {f : Option (Fin 8) → Site n}
    {W : Rigid.Mat n} {e : Site n → ℝ}

/-- The nonzero determinant criterion refers precisely to the selected
eight gaps, independently of the labeling of the remaining ones. -/
theorem gapJacobian_iff {r : GapVector → Site n → ℝ} {V : GapVector → Rigid.Mat n}
    (hr : AnalyticAt ℝ r x) (hb : ∀ᶠ y in 𝓝 x, FrameAt r V y) :
    (gapJacobian x (V x) f).det ≠ 0 ↔ Function.Injective (fderiv ℝ (selected r f) x) := by
  refine ⟨gapJacobian_injective hr hb,?_⟩
  intro hi
  rw [gapJacobian_eq hr hb]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp
    (fun u v h => hi (by simpa using h)))).ne_zero

def gapCosts (e : Site n → ℝ) (f : Option (Fin 8) → Site n) : Labels f → ℝ :=
  Sum.elim (fun i => e (f (some i)) - e (f none)) (fun j => e j - e (f none))

def physicalM (x : GapVector) (W : Rigid.Mat n) (f : Option (Fin 8) → Site n) : GapArray :=
  fun i j => Rotation.M (formAt (physicalWeights n) x) W (f none) (f (some i)) (f (some j))

def physicalR (x : GapVector) (W : Rigid.Mat n) (f : Option (Fin 8) → Site n) : GapArray :=
  fun i j => Rotation.R (formAt (physicalWeights n) x) W (f none) (f (some i)) (f (some j))

/-- The hypotheses are all at the prescribed parameter. In particular
there is no hypothesis of an analytic eigenframe in a neighborhood. -/
theorem proposition_9_1_at (h5 : E 5) (ha : AdmissibleAt n x)
    (hW : Wᵀ * W = 1) (he : atField n x * W = W * diagonal e)
    (hs : AppendixA.Separated e) (hf : Function.Injective f)
    (ho : StrictLeast e (f none)) (hd : (gapJacobian x W f).det ≠ 0)
    {H : ℝ} (hH : 0 < H) (p : LengthVector)
    (hw : ∀ w : List (Labels f), Word.cost (gapCosts e f) w = H ↔
      ∃ i, w = List.replicate (p i) (.inl i)) :
    TracialEightTransfer (physicalM x W f) (physicalR x W f) p := by
  obtain ⟨r,V,rfl,rfl,hr,hb⟩ := physical_frame ha hW he hs.1
  exact proposition_9_1_of_E_five h5 hf hr (gapJacobian_injective hr hb hd) hb hs ho hH p hw

section
variable {A : Type*} [Ring A] [Algebra ℝ A]

def score_9_7 (τ : A →ₗ[ℝ] ℝ) (P : Matrix (Fin 8) (Fin 8) A)
    (M R : GapArray) (p : LengthVector) (ℓ : GapVector) : ℝ :=
  (∑ i, (p i * M i i * τ (P i i ^ 2) + ℓ i * τ (P i i))) +
    ∑ i, ∑ j ∈ Finset.univ.erase i,
      (M i j * τ (P i i * P j j) + R i j * τ (P i j * P j i))

theorem score_9_7_eq (τ : A →ₗ[ℝ] ℝ) (P : Matrix (Fin 8) (Fin 8) A)
    (M R : GapArray) (p : LengthVector) (ℓ : GapVector) :
    score_9_7 τ P M R p ℓ = blockScore τ P
      (replaceDiag (fun i => p i * M i i) M) (offDiag R) ℓ := by
  rw [score_9_7,← Finset.sum_add_distrib,blockScore]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),pow_two]
  simp only [replaceDiag,offDiag,if_true,zero_mul,add_zero]
  rw [add_comm (_ * _) (ℓ i * _),add_assoc]
  apply congrArg ((ℓ i * τ (P i i)) + ·)
  apply congrArg ((p i * M i i * τ (P i i * P i i)) + ·)
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [if_neg (Ne.symm (Finset.mem_erase.mp hj).1)]

theorem score_9_7_corners [StarRing A] (τ : A →ₗ[ℝ] ℝ)
    (cyc : ∀ a b, τ (a*b) = τ (b*a)) (V : Fin 8 → A)
    (M R : GapArray) (p : LengthVector) (ℓ : GapVector) :
    score_9_7 τ (blocks V) M R p ℓ = cornerScore τ V
      (replaceDiag (fun i => p i * M i i) M) (offDiag R) ℓ :=
  (score_9_7_eq _ _ _ _ _ _).trans (blockScore_column τ cyc _ _ _ _)

end

/-- Proposition 9.1 with an arbitrary tracial source and the prescribed
partial trace on both sides of the inequality. -/
theorem proposition_9_1_score (h5 : E 5) (ha : AdmissibleAt n x)
    (hW : Wᵀ * W = 1) (he : atField n x * W = W * diagonal e)
    (hs : AppendixA.Separated e) (hf : Function.Injective f)
    (ho : StrictLeast e (f none)) (hd : (gapJacobian x W f).det ≠ 0)
    {H : ℝ} (hH : 0 < H) (p : LengthVector)
    (hw : ∀ w : List (Labels f), Word.cost (gapCosts e f) w = H ↔
      ∃ i, w = List.replicate (p i) (.inl i)) {η : ℝ} (hη : 0 < η) (hu : η < 8)
    (N : ScalarTrace.Model) (P : Matrix (Fin 8) (Fin 8) N.A) (hp : Solution N η P) (ℓ : GapVector) :
    ∃ (D : MatrixState Six.Front.DoubleLimit.U) (Q : Matrix (Fin 8) (Fin 8) D.A),
      Solution (ofMatrix D) η Q ∧
      score_9_7 D.real Q (physicalM x W f) (physicalR x W f) p ℓ ≤
        score_9_7 N.real P (physicalM x W f) (physicalR x W f) p ℓ := by
  obtain ⟨D,Q,hq,h⟩ := proposition_9_1_at h5 ha hW he hs hf ho hd hH p hw
    η hη hu N trivial P hp ℓ
  exact ⟨D,Q,hq,by rwa [score_9_7_eq,score_9_7_eq]⟩

end SynchronousBinary.Tsirelson.Threshold.Physical
