import SynchronousBinary.Shared.Projections.FiniteSpectralBlockCancellation
import SynchronousBinary.Shared.Analysis.UnitarySecondStage

/-! Actual two-stage block diagonalization with a cubic error constant depending
only on the finite list of spectral values, uniformly for self-adjoint contractions. -/
noncomputable section
namespace SynchronousBinary.FiniteSpectral
open UnitaryConjugation
open scoped BigOperators
variable {A I : Type*} [CStarAlgebra A] [Fintype I]

theorem two_stage_diagonal_approximation (e : I → A) (he : ∀ i, IsStarProjection (e i))
    (horth : ∀ i j, i≠j → e i*e j=0) (hsum : (∑ i, e i)=1)
    (ν : I → ℝ) (hν : ∀ i, ν i≠0) (U : A) (hU : IsSelfAdjoint U) (hUnorm : ‖U‖≤1) :
    let E := positiveProjection e ν
    let H := operator e ν
    let D := diagonalPart E U
    let O := crossPart E U
    let K := sylvester e ν U
    let L := sylvester e ν (K*D-D*K)
    let C := (1/2:ℝ) • (K*O-O*K)
    IsSelfAdjoint D ∧ IsSelfAdjoint C ∧ E*D=D*E ∧ E*C=C*E ∧
      ‖D‖≤2 ∧ ‖C‖≤3*sylvesterBound ν ∧
      ∀ t : ℝ, |t|≤1 →
        ‖orbit L (orbit K (H+t • U) t) (t^2)-(H+t • D+t^2 • C)‖≤normalFormBound ν*|t|^3 := by
  classical
  let E := positiveProjection e ν
  let H := operator e ν
  let D := diagonalPart E U
  let O := crossPart E U
  let K := sylvester e ν U
  let L := sylvester e ν (K*D-D*K)
  let C := (1/2:ℝ) • (K*O-O*K)
  let Q := K*D-D*K+C
  obtain ⟨hE,hH,hD,hC,hDO,hED,hEC,hK,hL,hKH,hLH,hKn,hLn,hDn⟩ :=
    two_stage_generators e he horth hsum ν hν U hU hUnorm
  change D+O=U at hDO
  change K*H-H*K= -O at hKH
  change L*H-H*L= -(K*D-D*K) at hLH
  have hS := sylvesterBound_nonneg ν
  have hN : 0≤∑ i, |ν i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hOn : ‖O‖≤3 := by
    have ho : O=U-D := by rw [←hDO]; abel
    rw [ho]
    exact (norm_sub_le _ _).trans (by linarith)
  have hCn : ‖C‖≤3*sylvesterBound ν := by
    calc
      _=(1/2:ℝ)*‖K*O-O*K‖ := by dsimp [C]; rw [norm_smul]; norm_num
      _≤(1/2:ℝ)*(2*‖K‖*‖O‖) := mul_le_mul_of_nonneg_left (commutator_norm_le K O) (by norm_num)
      _≤(1/2:ℝ)*(2*sylvesterBound ν*3) := by gcongr
      _=_ := by ring
  have hQn : ‖Q‖≤7*sylvesterBound ν := by
    calc
      _≤‖K*D-D*K‖+‖C‖ := norm_add_le _ _
      _≤2*‖K‖*‖D‖+3*sylvesterBound ν := add_le_add (commutator_norm_le K D) hCn
      _≤2*sylvesterBound ν*2+3*sylvesterBound ν := by gcongr
      _=_ := by ring
  have hHn : ‖H‖≤∑ i, |ν i| := operator_norm_le e he ν
  have hfirst : U+(K*H-H*K)=D := by rw [hKH,←hDO]; abel
  have hquad : (K*U-U*K)+(1/2:ℝ) • (K*(K*H-H*K)-(K*H-H*K)*K)=Q := by
    rw [hKH,←hDO]
    dsimp [Q,C]
    simp only [mul_add,add_mul,mul_neg,neg_mul]
    module
  have hsecond : Q+(L*H-H*L)=C := by rw [hLH]; dsimp [Q]; abel
  refine ⟨hD,hC,hED,hEC,hDn,hCn,?_⟩
  intro t ht
  apply (two_stage_remainder K L H U D Q C hK hL hfirst hquad hsecond t ht).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _≤8*(sylvesterBound ν)^3*(∑ i, |ν i|)+4*(sylvesterBound ν)^2*1+
        (4*(4*(sylvesterBound ν)^2)^2*(∑ i, |ν i|)+
          2*(4*(sylvesterBound ν)^2)*2+2*(4*(sylvesterBound ν)^2)*(7*sylvesterBound ν)) := by
      gcongr
    _=normalFormBound ν := by dsimp [normalFormBound]; ring

end SynchronousBinary.FiniteSpectral
