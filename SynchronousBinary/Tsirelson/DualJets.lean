import SynchronousBinary.Tsirelson.DualDecode
import SynchronousBinary.Tsirelson.PentagonalAmplification
import SynchronousBinary.Tsirelson.WeightedDiagonal

/-! §16.3. Continuity of the two Taylor coefficients, zero partial
trace, selfadjointness and all power moments in matrix ultraproducts.
Only the two real coefficients need to be retained when passing to a limit. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
noncomputable section
namespace SynchronousBinary.Tsirelson.Dual.Clusters
open scoped ComplexOrder CStarAlgebra
open Response Filter

open MatrixAnalysis Topology AppendixB

abbrev Physical (B : Type*) := Matrix Ix Ix B
abbrev Relation := Option (Ix × Ix)

variable {B : Type*} [Ring B] [StarRing B]

def residual (Y : Physical B) : Relation → B
  | none => ∑ i, Y i i
  | some (i,j) => star (Y j i) - Y i j

theorem residual_zero (Y : Physical B) :
    (∀ r, residual Y r = 0) ↔ IsSelfAdjoint Y ∧ (∑ i, Y i i) = 0 := by
  constructor
  · intro h
    refine ⟨?_, h none⟩
    unfold IsSelfAdjoint
    ext i j
    exact sub_eq_zero.mp (h (some (i,j)))
  · rintro ⟨hs,ht⟩ (_|⟨i,j⟩)
    · exact ht
    · apply sub_eq_zero.mpr
      exact congrArg (fun Z : Physical B => Z i j) hs.star_eq

def law (ρ : B → ℂ) (Y : Physical B) (k : ℕ) : ℝ := ∑ i, (ρ ((Y^k) i i)).re

def defect (ρ : B → ℂ) (Y : Physical B) (r : Relation) : ℝ :=
  (ρ (star (residual Y r) * residual Y r)).re

def slope (p : Rank) (κ : Ix → ℝ) (ρ : B → ℂ) (Y : Physical B) : ℝ :=
  energy p κ (fun i => (ρ (Y i i)).re) / 5

def curvature (F : EntryForm) (ρ : B → ℂ) (Y : Physical B) : ℝ :=
  (∑ i, ∑ j, F i j * (ρ (Y i.1 i.2 * Y j.1 j.2)).re) / 5

variable (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
local notation "U" => (hyperfilter ℕ : Filter ℕ)

theorem defect_zero (Y : Physical (Limit d)) :
    (∀ r, defect (targetTrace d hd) Y r = 0) ↔
      IsSelfAdjoint Y ∧ (∑ i, Y i i) = 0 := by
  rw [← residual_zero]
  constructor
  · intro h r
    apply (matrixUltratrace_faithful d hd (hyperfilter ℕ) _).mp
    exact Complex.ext (h r) (matrixUltratrace_gram_im d hd (hyperfilter ℕ) _)
  · intro h r
    simp [defect,h]

def ev (l : ℕ) : BoundedMatrixSequence d →+* CMatrix (d l) where
  toFun A := A.val l
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

abbrev Yseq := Physical (BoundedMatrixSequence d)
abbrev coord (A : Yseq d) (l : ℕ) := A.map (ev d l)
abbrev quotient (A : Yseq d) := A.map (Weighted.quot d)

theorem law_tendsto (A : Yseq d) (k : ℕ) :
    Tendsto (fun l => law normalizedTrace (coord d A l) k) U
      (𝓝 (law (targetTrace d hd) (quotient d A) k)) := by
  have hp {C : Type} [Ring C] (f : BoundedMatrixSequence d →+* C) :
      A.map f ^ k = (A^k).map f := (map_pow f.mapMatrix A k).symm
  unfold law coord quotient
  simp_rw [hp]
  exact tendsto_finsetSum _ fun i _ => Weighted.trace_tendsto d hd ((A^k) i i)

theorem defect_tendsto (A : Yseq d) (r : Relation) :
    Tendsto (fun l => defect normalizedTrace (coord d A l) r) U
      (𝓝 (defect (targetTrace d hd) (quotient d A) r)) := by
  have he (l) : residual (coord d A l) r = ev d l (residual A r) := by
    rcases r with _|⟨i,j⟩
    · simp [residual,coord]
    · rfl
  have hq : residual (quotient d A) r = Weighted.quot d (residual A r) := by
    rcases r with _|⟨i,j⟩
    · simp [residual,quotient]
    · simp only [residual,quotient,Matrix.map_apply, map_sub, Weighted.quot,
        ← matrixQuotientMk_star]
  unfold defect
  simp_rw [he,hq]
  rw [Weighted.quot, matrixQuotientMk_star, ← map_mul]
  exact Weighted.trace_tendsto d hd (star (residual A r) * residual A r)

theorem slope_tendsto (p : Rank) (κ : Ix → ℝ) (A : Yseq d) :
    Tendsto (fun l => slope p κ normalizedTrace (coord d A l)) U
      (𝓝 (slope p κ (targetTrace d hd) (quotient d A))) := by
  unfold slope energy
  exact (tendsto_finsetSum _ fun i _ =>
    (Weighted.trace_tendsto d hd (A i i)).const_mul (κ (p i))).div_const 5

theorem curvature_tendsto (F : EntryForm) (A : Yseq d) :
    Tendsto (fun l => curvature F normalizedTrace (coord d A l)) U
      (𝓝 (curvature F (targetTrace d hd) (quotient d A))) := by
  unfold curvature
  apply Tendsto.div_const
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  simp only [quotient, Matrix.map_apply, ← map_mul]
  exact (Weighted.trace_tendsto d hd (A i.1 i.2 * A j.1 j.2)).const_mul (F i j)

end SynchronousBinary.Tsirelson.Dual.Clusters
