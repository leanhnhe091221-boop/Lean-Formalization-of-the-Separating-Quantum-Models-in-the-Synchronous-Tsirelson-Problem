import SynchronousBinary.Tsirelson.Rigid
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Tactic.NoncommRing

/-! Reflection on the full real spectrum of a weighted pair. The proof uses
a resolvent identity and applies to continuous spectrum as well. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid

def Ends (u v : ℝ) : Set ℝ :=
  {x | x = u+v ∨ x = -(u+v) ∨ x = u-v ∨ x = -(u-v)}

section Algebra
variable {A : Type*} [Ring A] [Algebra ℝ A]

theorem pair_anticommutator {S T : A} (hS : S*S = 1) (hT : T*T = 1)
    (u v : ℝ) (D : A) (hd : D = u • S + v • T) :
    u • (D*S + S*D) = D*D + (u^2-v^2) • (1 : A) := by
  rw [hd]
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,hS,hT]
  module

theorem resolvent_identity {S D : A} {u v : ℝ}
    (h : u • (D*S + S*D) = D*D + (u^2-v^2) • (1 : A)) (x : ℝ) :
    let f := x^2+u^2-v^2
    let R := (2*u*x) • S - f • (1 : A)
    ((-x) • (1 : A) - D) * R =
      ((2*x) • D + (2*x^2-2*f) • (1 : A) - R) * (x • (1 : A) - D) := by
  dsimp only
  simp only [sub_mul,add_mul,mul_sub,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  calc
    _ = (- (2*x)) • (u • (D*S + S*D)) +
      (2*u*x) • (S*D) + (x^2+u^2-v^2) • D +
      (x*(x^2+u^2-v^2)) • (1 : A) - (2*u*x^2) • S := by module
    _ = _ := by rw [h]; module

theorem resolvent_product {S : A} (hS : S*S = 1) (u v x : ℝ) :
    let f := x^2+u^2-v^2
    ((2*u*x) • S + f • (1 : A)) * ((2*u*x) • S - f • (1 : A)) =
      (-(x^2-(u+v)^2)*(x^2-(u-v)^2)) • (1 : A) := by
  dsimp only
  simp only [add_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,hS]
  module

variable [StarRing A] [StarModule ℝ A]

omit [Algebra ℝ A] [StarModule ℝ A] in
lemma selfAdjoint_unit {P Y : A} (hp : IsSelfAdjoint P) (he : Y*P = 1) : IsUnit P := by
  have hr : P * star Y = 1 := by
    simpa only [star_mul,hp.star_eq,star_one] using congrArg star he
  have hh := left_inv_eq_right_inv he hr
  exact isUnit_iff_exists.mpr ⟨Y,by rw [hh,hr],he⟩

theorem spectrum_reflect {S T : A} (hs : IsSelfAdjoint S) (ht : IsSelfAdjoint T)
    (hS : S*S = 1) (hT : T*T = 1) {u v x : ℝ}
    (hx : x ∈ spectrum ℝ (u • S + v • T)) :
    x ∈ Ends u v ∨ -x ∈ spectrum ℝ (u • S + v • T) := by
  let D := u • S + v • T
  let P := x • (1 : A) - D
  let Q := (-x) • (1 : A) - D
  let f := x^2+u^2-v^2
  let R := (2*u*x) • S - f • (1 : A)
  let L := (2*u*x) • S + f • (1 : A)
  let c := -(x^2-(u+v)^2)*(x^2-(u-v)^2)
  let Z := (2*x) • D + (2*x^2-2*f) • (1 : A) - R
  by_contra! hh
  have hc : c ≠ 0 := by
    intro he
    apply hh.1
    rcases mul_eq_zero.mp he with h | h
    · exact (sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp (neg_eq_zero.mp h))).imp_right
        (fun he => Or.inl he)
    · exact Or.inr (Or.inr (sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h)))
  have hp : IsSelfAdjoint P := by
    simp only [IsSelfAdjoint,P,D,star_sub,star_smul,star_trivial,star_one,star_add,
      hs.star_eq,ht.star_eq]
  have hq : IsUnit Q := by
    simpa only [Q,D,Algebra.algebraMap_eq_smul_one] using spectrum.notMem_iff.mp hh.2
  obtain ⟨V,hV⟩ := hq.exists_left_inv
  have hQR : Q * R = Z * P :=
    resolvent_identity (pair_anticommutator hS hT u v D rfl) x
  have hLR : L * R = c • (1 : A) := resolvent_product hS u v x
  have he : (c⁻¹ • (L * (V * Z))) * P = 1 := by
    rw [smul_mul_assoc,mul_assoc,mul_assoc,← hQR,← mul_assoc V,hV,one_mul,
      hLR,smul_smul,inv_mul_cancel₀ hc,one_smul]
  apply spectrum.mem_iff.mp hx
  rw [Algebra.algebraMap_eq_smul_one]
  exact selfAdjoint_unit hp he

theorem spectrum_reflect_equal {S T : A} (hs : IsSelfAdjoint S) (ht : IsSelfAdjoint T)
    (hS : S*S = 1) (hT : T*T = 1) {x : ℝ} (hx : x ∈ spectrum ℝ (S+T)) :
    x = 2 ∨ x = -2 ∨ -x ∈ spectrum ℝ (S+T) := by
  have he := spectrum_reflect hs ht hS hT (u := 1) (v := 1) (x := x)
    (by simpa only [one_smul] using hx)
  simp only [one_smul] at he
  rcases he with h | h
  · change x = 1+1 ∨ x = -(1+1) ∨ x = 1-1 ∨ x = -(1-1) at h
    rcases h with h | h | h | h
    · left; linarith
    · right; left; linarith
    · right; right; rwa [show -x = x by linarith]
    · right; right; rwa [show -x = x by linarith]
  · exact Or.inr (Or.inr h)

end Algebra
end SynchronousBinary.Tsirelson.Rigid
