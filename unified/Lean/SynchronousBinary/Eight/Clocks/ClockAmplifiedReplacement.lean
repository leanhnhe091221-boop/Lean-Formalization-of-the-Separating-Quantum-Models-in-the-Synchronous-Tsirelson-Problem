import SynchronousBinary.Eight.Clocks.ClockAmplificationCoordinates
import SynchronousBinary.Eight.Clocks.ClockMatrixPullback
import SynchronousBinary.Eight.Clocks.ClockDiffuseReplacement
import SynchronousBinary.Shared.Analysis.RepresentedAmplifiedTrace

/-! A supported replacement in the canonical matrix amplification pulls
back to a trace-one projection over the original coefficient algebra. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace SynchronousBinary.ClockInterval
open Matrix HilbertMatrix MatrixSpectral ClockTrace
open scoped ComplexOrder
variable {n : ℕ} {J H : Type*} [Fintype J] [DecidableEq J]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem exists_amplified_clock_replacement (P : Partition n J) (x : Fin (n+1) → ℝ)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1)
    (b η : ℝ) (hb : 0<b) (hinterior : ∀ i, i≠P.first (P.label i) → b≤1-x i)
    (N : VonNeumannAlgebra H) (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hρ : ρ 1=1) (htr : ∀ a b, ρ (a*b)=ρ (b*a)) :
    let M := amplification (I := Fin (n+1) ⊕ Fin (n+1)) N
    let Φ := amplificationEquiv (I := Fin (n+1) ⊕ Fin (n+1)) N
    let T := representedTrace Φ ρ
    let Q₀ := Φ (scalarEmbedding (ClockScalar.q x (Equiv.refl _)))
    let Q₁ := Φ (scalarEmbedding (ClockScalar.q x (finRotate (n+1)).symm))
    let D := Φ (ClockPartition.compression P.label x (1 : Matrix J J N.toStarSubalgebra))
    (∀ R, T (star R*R)=0 → R=0) →
    VonNeumannProjection.Diffuse M → VonNeumannProjection.NormalOnProjections M T →
    ∀ G : M.toStarSubalgebra, IsStarProjection G → T G=1 →
    T (Q₀*G)=0 → (T (Q₁*G)).re≤η →
    Q₀*G=0 ∧ ∃ g : Matrix J J N.toStarSubalgebra,
      IsStarProjection g ∧ (∑ j, ρ (g j j))=1 ∧
      let G' := Φ (ClockPartition.compression P.label x g)
      IsStarProjection G' ∧ G'≤D ∧ T G'=1 ∧ G'*G=D*G ∧
      (Real.sqrt (T (star (G-G')*(G-G'))).re)^2=2*(T ((1-D)*G)).re ∧
      (Real.sqrt (T (star (G-G')*(G-G'))).re)^2≤(8*(n+1:ℝ)^2/b)*η := by
  dsimp only
  intro hfaith hdiff hnormal G hG htrace hzero hupper
  let M := amplification (I := Fin (n+1) ⊕ Fin (n+1)) N
  let Φ := amplificationEquiv (I := Fin (n+1) ⊕ Fin (n+1)) N
  let T := representedTrace Φ ρ
  let Q₀ := Φ (scalarEmbedding (ClockScalar.q x (Equiv.refl _)))
  let Q₁ := Φ (scalarEmbedding (ClockScalar.q x (finRotate (n+1)).symm))
  let D := Φ (ClockPartition.compression P.label x (1 : Matrix J J N.toStarSubalgebra))
  have hTtr := (representedTrace_properties Φ ρ hρ htr).2
  have hDt : T D=(Fintype.card J:ℂ) := by
    rw [show T D=∑ i, ρ (ClockPartition.compression P.label x (1 : Matrix J J N.toStarSubalgebra) i i)
      from representedTrace_map Φ ρ _]
    rw [ClockPartition.compression_trace P.label P.surjective x hx hx1 ρ htr]
    simp [hρ]
  have hsize : 1≤(T D).re := by
    rw [hDt,Complex.natCast_re]
    have : Nonempty J := ⟨P.label 0⟩
    exact_mod_cast Fintype.card_pos (α := J)
  have hD : IsStarProjection D :=
    (ClockPartition.compression_isProjection P.label P.surjective x hx hx1 1 (IsStarProjection.one _)).map Φ
  obtain ⟨hz,_,_,E,_,hE,hED,hEt,hEG,herr,hbound,_,_,_⟩ :=
    exists_clock_replacement P x hx hx1 b η hb hinterior M T hTtr hfaith hdiff hnormal
      Q₀ Q₁ D G (represented_clock_q N x _) (represented_clock_q N x _)
      (represented_partition_projection N P.label x) hG htrace hsize hzero hupper
  have hs : ClockPartition.compression P.label x (1 : Matrix J J N.toStarSubalgebra)*Φ.symm E=Φ.symm E := by
    have he := congrArg Φ.symm ((hE.le_iff_mul_eq_right hD).mp hED)
    simpa only [map_mul,D,Φ.symm_apply_apply] using he
  obtain ⟨g,hg,hge,hgc,hgt⟩ := ClockPartition.supported_matrix_pullback
    P.label P.surjective x hx hx1 ρ htr (Φ.symm E) (hE.map Φ.symm) hs
  have hrec : Φ (ClockPartition.compression P.label x g)=E := by rw [hgc,Φ.apply_symm_apply]
  refine ⟨hz,g,hg,?_,?_⟩
  · exact hgt.trans hEt
  · change IsStarProjection (Φ (ClockPartition.compression P.label x g)) ∧ _
    rw [hrec]
    exact ⟨hE,hED,hEt,hEG,herr,hbound⟩

end SynchronousBinary.ClockInterval
