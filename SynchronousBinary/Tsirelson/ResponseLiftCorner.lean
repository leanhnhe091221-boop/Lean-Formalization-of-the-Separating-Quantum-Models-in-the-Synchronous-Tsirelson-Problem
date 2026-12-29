import SynchronousBinary.Tsirelson.ResponseLiftComparison
import SynchronousBinary.Tsirelson.EmbeddingBlocks

/-! §12.3. Selection of a matrix projection at each corner and the
tracial comparison in the opposite direction. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.Response.Lift
open MatrixAnalysis Rigid.LinearRepair Blocks
open Phys (V response amp riesz bilinearLift)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Matrix.Norms.Frobenius CStarAlgebra
variable {d k : ℕ} {A : Type*} [CStarAlgebra A] [PartialOrder A]

lemma corner_identity (θ : A →ₚ[ℂ] ℂ) (Q : Fin d → A) (ρ : Fin d → ℝ) (X : Fin d → A) :
    -pair θ (center Q) X + bias θ ρ (center Q) =
      -∑ i, ((θ (Q i * (X i + ρ i • 1))).re -
        (θ (X i + ρ i • 1)).re / 2 - |ρ i| / 2) := by
  rw [pair,bias,← Finset.sum_neg_distrib,← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [center,sub_mul,one_mul,mul_add,mul_smul_comm,mul_one,smul_mul_assoc,
    map_sub,map_add,← Complex.coe_smul,map_smul,smul_eq_mul,Complex.re_ofReal_mul,
    Complex.add_re,Complex.sub_re]
  ring

theorem matrix_corner (X : Fin d → CMatrix k) (hX : ∀ i, IsSelfAdjoint (X i))
    (ρ : Fin d → ℝ) :
    ∃ Q : Fin d → CMatrix k, (∀ i, IsStarProjection (Q i)) ∧
      -pair (matrixTrace k) (center Q) X + bias (matrixTrace k) ρ (center Q) =
        -∑ j, ((normalizedTrace (cfc (fun x : ℝ => |x|) (X j + ρ j • (1 : CMatrix k)))).re -
          |ρ j|)/2 := by
  let Z (i : Fin d) := X i + ρ i • (1 : CMatrix k)
  have hz (i) : Matrix.IsHermitian (Z i) := by
    have he : IsSelfAdjoint (Z i) := by
      unfold IsSelfAdjoint Z
      rw [star_add,(hX i).star_eq,star_smul,star_trivial (ρ i),star_one]
    exact he
  choose Q hQ hval using fun i => (absolute_variational (hz i)).1
  refine ⟨Q,hQ,?_⟩
  rw [corner_identity]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [matrixTrace_eq,matrixTrace_eq,normalizedTrace_mul_comm]
  change (normalizedTrace (Z i * Q i)).re - (normalizedTrace (Z i)).re / 2 - _ =
    ((normalizedTrace (cfc (fun x : ℝ => |x|) (Z i))).re - _)/2
  rw [sub_div,← hval i]

/-- The actual spectral cuts for the diagonal increments of (12.5). -/
theorem select_corner (X : CMatrix (d*k)) (hX : IsSelfAdjoint X) (ρ : Fin d → ℝ)
    (w f : ℝ) (hew : |w + ∑ j, ((normalizedTrace (cfc (fun x : ℝ => |x|)
      (block X j + ρ j • (1 : CMatrix k)))).re - |ρ j|)/2| ≤ f) :
    ∃ Q : Fin d → CMatrix k, (∀ i, IsStarProjection (Q i)) ∧
      |-pair (matrixTrace k) (center Q) (block X) + bias (matrixTrace k) ρ (center Q) - w| ≤ f := by
  obtain ⟨Q,hq,he⟩ := matrix_corner (block X) (block_sa X hX) ρ
  exact ⟨Q,hq,by rw [he,neg_sub_left,abs_neg]; exact hew⟩

theorem lower_from_corner (H : V d →L[ℝ] V d) (g : Fin d → V d) (l : Fin d → ℝ)
    (X : CMatrix (d*k)) (hX : IsSelfAdjoint X) (Y : Mat (CMatrix k) d)
    (s w cost e f η err : ℝ)
    (hew : |w + ∑ j, ((normalizedTrace (cfc (fun x : ℝ => |x|)
      (block X j + (-l) j • (1 : CMatrix k)))).re - |(-l) j|)/2| ≤ f)
    (hr : ∀ Q : Fin d → CMatrix k, (∀ i, IsStarProjection (Q i)) →
      pair (matrixTrace k) (center Q) (block X) ≤
        pair (matrixTrace k) (center Q) (fun i => read (g i).val Y) + η)
    (hs : ∀ Q : Fin d → CMatrix k, (∀ i, IsStarProjection (Q i)) →
      bilinearLift H (matrixTrace k) (amp (riesz H g) (center Q)) Y -
        bilinearLift H (matrixTrace k) (amp (riesz H g) (center Q)) (amp (riesz H g) (center Q)) / 2 ≤
        s + e)
    (hc : s + w + e + (f + η) ≤ cost + err) :
    ∃ Q : Fin d → CMatrix k, (∀ i, IsStarProjection (Q i)) ∧
      LowerEstimate H g (matrixTrace k) Q l cost err := by
  obtain ⟨Q,hq,hb⟩ := select_corner X hX (-l) w f hew
  exact ⟨Q,hq,Y,s,w,e,f+η,hs Q hq,by linarith only [hr Q hq,(abs_le.mp hb).2],hc⟩

variable [StarOrderedRing A]

theorem tracial_corner (θ : A →ₚ[ℂ] ℂ) (cyc : ∀ a b, θ (a*b) = θ (b*a))
    (Q : Fin d → A) (hq : ∀ i, IsStarProjection (Q i))
    (X : Fin d → A) (hX : ∀ i, IsSelfAdjoint (X i)) (ρ : Fin d → ℝ) :
    -(∑ i, ((θ (CFC.abs (X i + ρ i • 1))).re - |ρ i|)/2) ≤
      -pair θ (center Q) X + bias θ ρ (center Q) := by
  rw [corner_identity,neg_le_neg_iff]
  refine Finset.sum_le_sum fun i _ => ?_
  let Z := X i + ρ i • (1:A)
  have hz : IsSelfAdjoint Z := by
    unfold IsSelfAdjoint Z
    rw [star_add,(hX i).star_eq,star_smul,star_trivial (ρ i),star_one]
  have h := TracialPositivePart.projection_pairing_le_posPart θ cyc (Q i) Z (hq i) hz
  have hh := congrArg (fun Y => (θ Y).re) (CFC.posPart_sub_negPart Z hz)
  rw [map_sub,Complex.sub_re] at hh
  change (θ (Q i * Z)).re - (θ Z).re / 2 - |ρ i| / 2 ≤ ((θ (CFC.abs Z)).re - |ρ i|)/2
  rw [← CFC.posPart_add_negPart Z hz,map_add θ Z⁺ Z⁻,Complex.add_re]
  linarith only [h,hh]

theorem upper_from_corner (H : V d →L[ℝ] V d) (g : Fin d → V d) (l : Fin d → ℝ)
    (θ : A →ₚ[ℂ] ℂ) (cyc : ∀ a b, θ (a*b) = θ (b*a))
    (Q : Fin d → A) (hq : ∀ i, IsStarProjection (Q i))
    (X : Fin d → A) (hX : ∀ i, IsSelfAdjoint (X i))
    (s w cost e f η err : ℝ)
    (hew : |w + ∑ j, ((θ (CFC.abs (X j + (-l) j • 1))).re - |(-l) j|)/2| ≤ f)
    (hr : pair θ (center Q) (fun i => read (g i).val (amp (riesz H g) (center Q))) ≤
      pair θ (center Q) X + η)
    (hs : s ≤ bilinearLift H θ (amp (riesz H g) (center Q)) (amp (riesz H g) (center Q)) / 2 + e)
    (hc : cost + e + (f + η) ≤ s + w + err) :
    UpperEstimate H g θ Q l cost err := by
  have h := tracial_corner θ cyc Q hq X hX (-l)
  exact ⟨s,w,e,f+η,hs,by linarith only [h,hr,(abs_le.mp hew).2],hc⟩

end SynchronousBinary.Tsirelson.Response.Lift
