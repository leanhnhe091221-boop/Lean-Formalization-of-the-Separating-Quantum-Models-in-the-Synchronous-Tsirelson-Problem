import SynchronousBinary.Tsirelson.SplitTrial

/-! Inverse Pauli coordinates of a self-adjoint finite displacement. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Split
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {A : Type} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

private theorem unpack_pauli (W : Half A) (hw : IsSelfAdjoint W) :
    ∃ b z r g : A, IsSelfAdjoint b ∧ IsSelfAdjoint z ∧ IsSelfAdjoint r ∧
      IsSelfAdjoint g ∧ W = pauli b z r g := by
  have he (i j) : star (W i j) = W j i :=
    congrFun (congrFun (show Wᴴ = W from hw) j) i
  let g := Complex.I • dif (W 0 1) (W 1 0)
  refine ⟨mid (W 0 0) (W 1 1),dif (W 0 0) (W 1 1),
    mid (W 0 1) (W 1 0),g,?_,?_,?_,?_,?_⟩
  · change star _ = _
    simp [mid,star_smul,he]
  · change star _ = _
    simp [dif,star_smul,he]
  · change star _ = _
    simp [mid,star_smul,he,add_comm]
  · change star g = g
    have hd : star (dif (W 0 1) (W 1 0)) = -dif (W 0 1) (W 1 0) := by
      simp [dif,star_smul,he]
      <;> module
    unfold g
    rw [star_smul,hd]
    simp
  · have hg : Complex.I • g = -dif (W 0 1) (W 1 0) := by
      rw [show g = Complex.I • dif (W 0 1) (W 1 0) from rfl,smul_smul,
        Complex.I_mul_I,neg_one_smul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauli,hg,mid_add_dif,mid_sub_dif,← sub_eq_add_neg]

theorem coordinates {x y t : ℝ} (hn : x^2+y^2=1) (ht : t ≠ 0)
    (s : ℝ) (Z : Half A) (hz : IsSelfAdjoint Z) :
    ∃ b c f g : A, IsSelfAdjoint b ∧ IsSelfAdjoint c ∧ IsSelfAdjoint f ∧
      IsSelfAdjoint g ∧ Z = carrier s x y + (t:ℂ) •
        pauli b ((x:ℂ) • c - (y:ℂ) • f) ((y:ℂ) • c + (x:ℂ) • f) g := by
  let W := (t:ℂ)⁻¹ • (Z - carrier s x y)
  have hw : IsSelfAdjoint W := by
    change star W = W
    simp [W,star_smul,hz.star_eq,(carrier_sa (A := A) s x y).star_eq]
  obtain ⟨b,z,r,g,hb,hz',hr,hg,he⟩ := unpack_pauli W hw
  let c := (x:ℂ) • z + (y:ℂ) • r
  let f := (x:ℂ) • r - (y:ℂ) • z
  have hc : IsSelfAdjoint c := by
    change star c = c
    simp [c,star_smul,hz'.star_eq,hr.star_eq]
  have hf : IsSelfAdjoint f := by
    change star f = f
    simp [f,star_smul,hz'.star_eq,hr.star_eq]
  have h : (x:ℂ)^2 + (y:ℂ)^2 = 1 := by exact_mod_cast hn
  have h1 : (x:ℂ) • c - (y:ℂ) • f = z := by
    calc
      _ = ((x:ℂ)^2 + (y:ℂ)^2) • z := by unfold c f; module
      _ = z := by rw [h,one_smul]
  have h2 : (y:ℂ) • c + (x:ℂ) • f = r := by
    calc
      _ = ((x:ℂ)^2 + (y:ℂ)^2) • r := by unfold c f; module
      _ = r := by rw [h,one_smul]
  refine ⟨b,c,f,g,hb,hc,hf,hg,?_⟩
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  rw [h1,h2,← he,show W = (t:ℂ)⁻¹ • (Z - carrier s x y) from rfl,
    smul_smul,mul_inv_cancel₀ ht',one_smul]
  abel

end SynchronousBinary.Tsirelson.Split
