import SynchronousBinary.Shared.Projections.SpectralGapBounds
import SynchronousBinary.Shared.Projections.FiniteSpectralBlockCancellation
import SynchronousBinary.Shared.Projections.ProjectionCornerPositivePart

/-! The actual finite spectral corners keep their signs under the uniform
normal-form perturbation; hence its positive part is the positive corner. -/
noncomputable section
namespace SynchronousBinary.FiniteSpectral
open scoped ComplexOrder CStarAlgebra BigOperators
variable {A I : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Fintype I]

lemma sign_operator_commutes (e : I → A) (he : ∀ i, IsStarProjection (e i))
    (horth : ∀ i j, i≠j → e i*e j=0) (ν : I → ℝ) (s : Finset I) :
    (∑ i∈s, e i)*operator e ν=operator e ν*(∑ i∈s, e i) := by
  classical
  rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [projection_operator e he horth,operator_projection e he horth]

theorem sign_corner_gap (e : I → A) (he : ∀ i, IsStarProjection (e i))
    (horth : ∀ i j, i≠j → e i*e j=0) (hsum : (∑ i, e i)=1)
    (ν : I → ℝ) (hν : ∀ i, ν i≠0) :
    let E := positiveProjection e ν
    let H := operator e ν
    spectralGap ν • E≤E*H*E ∧ (1-E)*H*(1-E)≤(-spectralGap ν) • (1-E) := by
  classical
  obtain ⟨hE,hF,hs,_⟩ := sign_projections e he horth hsum ν hν
  have hEF : negativeProjection e ν=1-positiveProjection e ν := by rw [←hs]; abel
  have hpos := sign_operator_commutes e he horth ν (Finset.univ.filter (fun i => 0<ν i))
  have hneg := sign_operator_commutes e he horth ν (Finset.univ.filter (fun i => ν i<0))
  constructor
  · rw [corner_of_commutes _ _ hE hpos,positiveProjection,Finset.sum_mul,Finset.smul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [projection_operator e he horth]
    have hb := spectralGap_le ν hν i
    rw [abs_of_pos (Finset.mem_filter.mp hi).2] at hb
    exact smul_le_smul_of_nonneg_right hb (he i).nonneg
  · rw [←hEF,corner_of_commutes _ _ hF hneg,negativeProjection,Finset.sum_mul,Finset.smul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [projection_operator e he horth]
    have hb := spectralGap_le ν hν i
    rw [abs_of_neg (Finset.mem_filter.mp hi).2] at hb
    exact smul_le_smul_of_nonneg_right (by linarith) (he i).nonneg

theorem operator_positive_part (e : I → A) (he : ∀ i, IsStarProjection (e i))
    (horth : ∀ i j, i≠j → e i*e j=0) (hsum : (∑ i, e i)=1)
    (ν : I → ℝ) (hν : ∀ i, ν i≠0) :
    (operator e ν)⁺=positiveProjection e ν*operator e ν*positiveProjection e ν := by
  classical
  have hE := (sign_projections e he horth hsum ν hν).1
  have hEH := sign_operator_commutes e he horth ν (Finset.univ.filter (fun i => 0<ν i))
  obtain ⟨hp,hn⟩ := sign_corner_gap e he horth hsum ν hν
  apply positive_part_of_corners _ _ hE hEH
  · exact (smul_nonneg (spectralGap_pos ν).le hE.nonneg).trans hp
  · exact hn.trans (smul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (spectralGap_pos ν).le) hE.one_sub.nonneg)

theorem normal_form_positive_part (e : I → A) (he : ∀ i, IsStarProjection (e i))
    (horth : ∀ i j, i≠j → e i*e j=0) (hsum : (∑ i, e i)=1)
    (ν : I → ℝ) (hν : ∀ i, ν i≠0) (D C : A)
    (hD : IsSelfAdjoint D) (hC : IsSelfAdjoint C)
    (hED : positiveProjection e ν*D=D*positiveProjection e ν)
    (hEC : positiveProjection e ν*C=C*positiveProjection e ν)
    (hDn : ‖D‖≤2) (hCn : ‖C‖≤3*sylvesterBound ν)
    (t : ℝ) (ht : |t|<expansionRadius ν) :
    (operator e ν+t • D+t^2 • C)⁺=
      positiveProjection e ν*(operator e ν+t • D+t^2 • C)*positiveProjection e ν := by
  classical
  let E := positiveProjection e ν
  let H := operator e ν
  let W := t • D+t^2 • C
  have hE := (sign_projections e he horth hsum ν hν).1
  have hEH := sign_operator_commutes e he horth ν (Finset.univ.filter (fun i => 0<ν i))
  change E*H=H*E at hEH
  have hW : IsSelfAdjoint W := by
    change star (t • D+t^2 • C)=t • D+t^2 • C
    simp only [star_add,star_smul,star_trivial,hD.star_eq,hC.star_eq]
  have hEW : E*W=W*E := by
    simp only [W,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,hED,hEC,E]
  have hX : E*(H+W)=(H+W)*E := by rw [mul_add,add_mul,hEH,hEW]
  obtain ⟨hp,hn⟩ := sign_corner_gap e he horth hsum ν hν
  obtain ⟨hpos,hneg⟩ := corner_signs_stable E H W hE hW (spectralGap ν)
    (normal_perturbation_small ν D C hDn hCn t ht).2.le hp hn
  simpa only [W,add_assoc] using positive_part_of_corners E (H+W) hE hX hpos hneg

end SynchronousBinary.FiniteSpectral
