import SynchronousBinary.Tsirelson.WordShiftBlockMap
import SynchronousBinary.Tsirelson.WordShiftDeform
import SynchronousBinary.Tsirelson.WordShiftUnits
import SynchronousBinary.Tsirelson.RigidPhysicalBase
import SynchronousBinary.Tsirelson.FlowSectionRotate

/-! The trial amplification and the inverse block description of the
competing tuples in the common moving basis. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Shift
open Physical ScalarTrace
open Six.Front.DoubleLimit (U)
open Matrix
open scoped Topology ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000

def asReal {A B : Type} [CStarAlgebra A] [CStarAlgebra B] (φ : A →⋆ₐ[ℂ] B) : A →⋆ₐ[ℝ] B where
  toFun := φ
  map_zero' := map_zero φ
  map_one' := map_one φ
  map_add' := map_add φ
  map_mul' := map_mul φ
  map_star' := map_star φ
  commutes' t := by rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
    Rigid.map_real φ,map_one]

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
  {c f : I → ℝ} {K : ShiftKernel (Option I)} {κ t μ δ ρ M ε H : ℝ}

theorem trial_model_of {D : Model → Prop} (amp : HasAmplifications D)
    {N : Model} (hN : D N) (n : ℕ) :
    ∃ (T : Model) (Φ : Big (Rigid.Site n) N.A →⋆ₐ[ℝ] T.A),
      D T ∧ ∀ x, T.real (Φ x) = bigTrace (Rigid.Site n) N.real x := by
  obtain ⟨T,φ,hT,hφ⟩ := amp N hN (2*n+1) (by omega)
  let ψ := (CStarMatrix.ofMatrixStarAlgEquiv (n:=Rigid.Site n) (A:=N.A)).symm.toStarAlgHom
  refine ⟨T,asReal (φ.comp ψ),hT,?_⟩
  intro x
  have eq := congrArg Complex.re (hφ (ψ x))
  rw [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,
    Complex.re_sum] at eq
  change (T.τ (φ (ψ x))).re = (∑ i, (N.τ (ψ x i i)).re) / Fintype.card (Rigid.Site n)
  rw [Fintype.card_fin,← eq]
  exact (mul_div_cancel_left₀ _ (by positivity)).symm

theorem trial_model {N : Model} (hN : Tested 5 N) (n : ℕ) :
    ∃ (T : Model) (Φ : Big (Rigid.Site n) N.A →⋆ₐ[ℝ] T.A),
      Tested 5 T ∧ ∀ x, T.real (Φ x) = bigTrace (Rigid.Site n) N.real x :=
  trial_model_of (tested_amplifications 5) hN n

def complexConj {A : Type} [CStarAlgebra A] (u : A) (h : star u * u = 1)
    (h' : u * star u = 1) : A →⋆ₐ[ℂ] A where
  toFun := conjugate u h h'
  map_zero' := map_zero _
  map_one' := map_one _
  map_add' := map_add _
  map_mul' := map_mul _
  map_star' := map_star _
  commutes' t := by
    change star u * algebraMap ℂ A t * u = _
    rw [Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,smul_mul_assoc,h]

def moving (p : Rigid.Weights n) (V : Rigid.Mat n) (hv : Vᵀ * V = 1) :=
  (ofWeights p).rotate V hv

theorem competing_model (C : MatrixState U) (p : Rigid.Weights n) (V : Rigid.Mat n)
    (hv : Vᵀ * V = 1) (Y : Fin 4 → C.A)
    (hn : Rigid.Near p ε (Y 0) (Y 1) (Y 2) (Y 3)) :
    ∃ (D : MatrixState U) (Φ : C.A →⋆ₐ[ℝ] Big (Rigid.Site n) D.A),
      (∀ x, bigTrace (Rigid.Site n) D.real (Φ x) = C.real x) ∧
      ∀ i, ‖Φ (Y i) - tensor ((moving p V hv).s i) (1:D.A)‖ < ε := by
  obtain ⟨E,hE,h₀,h₁,h₂,h₃⟩ := hn
  obtain ⟨D,φ,htr,hbase⟩ := units_coordinates hE
  let ψ := CStarMatrix.ofMatrixStarAlgEquiv.toStarAlgHom.comp φ
  let v := tensor (cplx V) (1:D.A)

  have hs : star v * v = 1 := by
    rw [show star v = _ from tensor_star _ _,tensor_mul,star_one,one_mul,star_cplx,
      Rotation.inv V hv,tensor_one]
  have ht : v * star v = 1 := by
    rw [show star v = _ from tensor_star _ _,tensor_mul,star_one,one_mul,star_cplx,
      Rotation.inv' V hv,tensor_one]
  let Φ := (complexConj v hs ht).comp ψ
  refine ⟨D,asReal Φ,?_,?_⟩
  · intro x
    change bigTrace (Rigid.Site n) D.real (conjugate v hs ht (ψ x)) = _
    rw [conjugate_trace v hs ht _ (bigTrace_cyclic D.real D.cyclic)]
    change (∑ i, D.real (φ x i i)) / Fintype.card (Rigid.Site n) = _
    rw [htr,mul_div_cancel_left₀ _ (by positivity)]
  · intro i
    have hy (i) : ‖Y i - Rigid.amplify E (realS p i)‖ < ε := by
      fin_cases i
      · exact h₀
      · exact h₁
      · exact h₂
      · exact h₃
    have hψ (m : Rigid.Mat n) : ψ (Rigid.amplify E m) = tensor (cplx m) (1:D.A) := by
      apply CStarMatrix.ext
      intro i j
      rw [tensor_apply,cplx_apply,Complex.coe_smul]
      exact hbase m i j
    have he : Φ (Rigid.amplify E (realS p i)) = tensor ((moving p V hv).s i) (1:D.A) := by
      change star v * ψ _ * v = tensor (cplx Vᵀ * cplx (realS p i) * cplx V) _
      rw [hψ,show star v = _ from tensor_star _ _,star_cplx,star_one,tensor_mul,
        tensor_mul,one_mul,one_mul]

    change ‖Φ (Y i) - _‖ < ε
    rw [← he,← map_sub]
    exact (NonUnitalStarAlgHom.norm_apply_le Φ _).trans_lt (hy i)

end SynchronousBinary.Tsirelson.Word.Shift
