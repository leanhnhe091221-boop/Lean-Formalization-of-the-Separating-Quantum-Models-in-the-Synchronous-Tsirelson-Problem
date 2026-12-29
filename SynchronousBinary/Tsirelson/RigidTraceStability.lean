import SynchronousBinary.Tsirelson.RigidTraceConjugacy

/-! Lemma 7.3 in the presence of projection comparison, rounding and polar
completion. The constant depends only on the number of sites. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 85000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid.LinearRepair
open scoped ComplexOrder
open Reduction
universe u
variable {B : Type*} [CStarAlgebra B] {n : ℕ}

def reflect (p : B) := (2:ℝ) • p - 1
def base (F : Site n → Site n → B) (M : Mat n) := (1/2:ℝ) • (1 + Rigid.amplify F M)

lemma reflect_adj {p : B} (hp : IsStarProjection p) : IsSelfAdjoint (reflect p) := by
  simp only [reflect,IsSelfAdjoint,star_sub,star_smul,star_trivial,hp.isSelfAdjoint.star_eq,star_one]

lemma reflect_sq {p : B} (hp : IsStarProjection p) : reflect p * reflect p = 1 := by
  simp only [reflect,sub_mul,mul_sub,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,hp.isIdempotentElem.eq]
  module

variable [PartialOrder B] [StarOrderedRing B]
lemma norm_real_smul (τ : B →ₚ[ℂ] ℂ) (x : B) {r : ℝ} (hr : 0 ≤ r) :
    ‖τ.toPreGNS (r • x)‖ = r * ‖τ.toPreGNS x‖ := by
  rw [show r • x = (r:ℂ) • x by rw [Complex.coe_smul],map_smul,norm_smul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]

def η (n : ℕ) (τ : B →ₚ[ℂ] ℂ) (p q r s : B) :=
  ‖τ.toPreGNS (p+q+r+s-(2+2/size n) • (1:B))‖

lemma reflect_defect (n : ℕ) (τ : B →ₚ[ℂ] ℂ) (p q r s : B) :
    ‖τ.toPreGNS ((reflect p+reflect q)+(reflect r+reflect s)-(4/size n) • (1:B))‖ =
      2*η n τ p q r s := by
  unfold η
  rw [← norm_real_smul τ _ (by norm_num : (0:ℝ) ≤ 2)]
  congr 2
  unfold reflect
  module

lemma reflect_dist (τ : B →ₚ[ℂ] ℂ) (F : Site n → Site n → B) (M : Mat n)
    (p u : B) (hu : u * star u = 1) :
    ‖τ.toPreGNS (p-u*base F M*star u)‖ =
      (1/2:ℝ)*‖τ.toPreGNS (reflect p-u*Rigid.amplify F M*star u)‖ := by
  rw [← norm_real_smul τ _ (by norm_num : (0:ℝ) ≤ 1/2)]
  congr 2
  rw [base,reflect,mul_smul_comm,mul_add,mul_one,smul_mul_assoc,add_mul,hu]
  module

def distance (τ : B →ₚ[ℂ] ℂ) (F : Site n → Site n → B) (p q r s u : B) :=
  Real.sqrt (sq τ (p-u*base F (caseII n).first.S*star u) +
    sq τ (q-u*base F (caseII n).first.T*star u) +
    sq τ (r-u*base F (caseII n).second.S*star u) +
    sq τ (s-u*base F (caseII n).second.T*star u))

lemma distance_bound (τ : B →ₚ[ℂ] ℂ) (F : Site n → Site n → B)
    (p q r s u : B) (hu : u * star u = 1) {a b d e : ℝ}
    (ha : ‖τ.toPreGNS (reflect p-u*Rigid.amplify F (caseII n).first.S*star u)‖ ≤ a)
    (hb : ‖τ.toPreGNS (reflect q-u*Rigid.amplify F (caseII n).first.T*star u)‖ ≤ b)
    (hd : ‖τ.toPreGNS (reflect r-u*Rigid.amplify F (caseII n).second.S*star u)‖ ≤ d)
    (he : ‖τ.toPreGNS (reflect s-u*Rigid.amplify F (caseII n).second.T*star u)‖ ≤ e) :
    distance τ F p q r s u ≤ a+b+d+e := by
  have aux {x : B} {M : Mat n} {a : ℝ}
      (h : ‖τ.toPreGNS (reflect x-u*Rigid.amplify F M*star u)‖ ≤ a) :
      ‖τ.toPreGNS (x-u*base F M*star u)‖ ≤ a := by
    rw [reflect_dist _ _ _ _ _ hu]
    linarith [norm_nonneg (τ.toPreGNS (reflect x-u*Rigid.amplify F M*star u))]
  have sum4 {w x y z : ℝ} (hw : 0 ≤ w) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
      Real.sqrt (w^2+x^2+y^2+z^2) ≤ w+x+y+z := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith [mul_nonneg hw hx,mul_nonneg hw hy,mul_nonneg hx hy,mul_nonneg hw hz,mul_nonneg hx hz,mul_nonneg hy hz]⟩
  exact (sum4 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)).trans
    (add_le_add (add_le_add (add_le_add (aux ha) (aux hb)) (aux hd)) (aux he))

namespace Trial
variable (c : ℕ → Trial.{u})

lemma q_rigid (S T U V : Sections c)
    (hs : IsSelfAdjoint S) (ht : IsSelfAdjoint T) (hu : IsSelfAdjoint U) (hv : IsSelfAdjoint V)
    (hS : S*S=1) (hT : T*T=1) (hU : U*U=1) (hV : V*V=1)
    (hd : ∀ k, ‖(c k).τ.toPreGNS (S k+T k+(U k+V k)-(4/size n) • (1:(c k).A))‖ =
      2*(c k).η) :
    Amplification (caseII n) (q c S) (q c T) (q c U) (q c V) := by
  have he : q c (S+T+(U+V)-(4/size n) • (1:Sections c)) = 0 :=
    (q_zero c _).mpr ⟨2,by norm_num,fun k => (hd k).le⟩
  rw [map_sub,map_add,map_add,map_add,map_smul,map_one,sub_eq_zero] at he
  apply algebraic_rigidity n (hs.map _) (ht.map _) (hu.map _) (hv.map _)
    (by rw [← map_mul,hS,map_one]) (by rw [← map_mul,hT,map_one])
    (by rw [← map_mul,hU,map_one]) (by rw [← map_mul,hV,map_one]) he
  · rw [← map_add]
    exact drifts c _ ((norm_add_le _ _).trans (by linarith [sym_norm hs hS,sym_norm ht hT]))
  · rw [show q c S + q c T = (4/size n) • (1 : Target c) - q c (U+V) by
          rw [map_add,← he,add_sub_cancel_right]]
    exact lower_bound c _ ((norm_add_le _ _).trans (by linarith [sym_norm hu hU,sym_norm hv hV]))
      _ (div_pos (by norm_num) (size_pos n))

lemma sequence_bound (F : ∀ k, Site n → Site n → (c k).A)
    (hf : ∀ k, Rigid.MatrixUnits (F k))
    (P Q R Z : ∀ k, (c k).A)
    (hp : ∀ k, IsStarProjection (P k)) (hq : ∀ k, IsStarProjection (Q k))
    (hr : ∀ k, IsStarProjection (R k)) (hz : ∀ k, IsStarProjection (Z k))
    (he : ∀ k, LinearRepair.η n (c k).τ (P k) (Q k) (R k) (Z k) = (c k).η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k, ∃ u : (c k).A, star u*u=1 ∧ u*star u=1 ∧
      distance (c k).τ (F k) (P k) (Q k) (R k) (Z k) u ≤ K * (c k).η := by
  let A := fun k => (c k).A
  obtain ⟨S,hs,hS,s⟩ := section_symmetry A (fun i => reflect (P i)) (fun i => reflect_adj (hp i)) (fun i => reflect_sq (hp i))
  obtain ⟨T,ht,hT,t⟩ := section_symmetry A (fun i => reflect (Q i)) (fun i => reflect_adj (hq i)) (fun i => reflect_sq (hq i))
  obtain ⟨U,hu,hU,u⟩ := section_symmetry A (fun i => reflect (R i)) (fun i => reflect_adj (hr i)) (fun i => reflect_sq (hr i))
  obtain ⟨V,hv,hV,v⟩ := section_symmetry A (fun i => reflect (Z i)) (fun i => reflect_adj (hz i)) (fun i => reflect_sq (hz i))
  let G (i j : Site n) := bounded c (fun k => F k i j) (fun k => (hf k).norm_le i j)
  obtain ⟨E,hE,h₁,h₂,h₃,h₄⟩ := q_rigid c (n := n) S T U V hs ht hu hv hS hT hU hV (by
    intro k; rw [s,t,u,v,reflect_defect,he])
  obtain ⟨W,hW,hg⟩ := q_conjugacy c E hE G hf
  obtain ⟨a,ha,ha'⟩ := amp_error c E G W hg h₁
  obtain ⟨b,hb,hb'⟩ := amp_error c E G W hg h₂
  obtain ⟨d,hd,hd'⟩ := amp_error c E G W hg h₃
  obtain ⟨e,he',he''⟩ := amp_error c E G W hg h₄
  refine ⟨a+b+d+e,by positivity,fun k => ⟨W k,(hW k).1,(hW k).2,?_⟩⟩
  rw [add_mul,add_mul,add_mul]
  apply distance_bound _ _ _ _ _ _ _ (hW k).2
  · rw [← s]; exact ha' k
  · rw [← t]; exact hb' k
  · rw [← u]; exact hd' k
  · rw [← v]; exact he'' k

end Trial

theorem repair_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (B : Type u) [CStarAlgebra B] [Nontrivial B] [PartialOrder B] [StarOrderedRing B]
      (τ : B →ₚ[ℂ] ℂ), Repairable τ → ∀ F : Site n → Site n → B, Rigid.MatrixUnits F →
      ∀ p q r s : B, IsStarProjection p → IsStarProjection q → IsStarProjection r →
        IsStarProjection s → ∃ u : B, star u*u=1 ∧ u*star u=1 ∧
        distance τ F p q r s u ≤ C * η n τ p q r s := by
  by_contra! h
  choose B instB nonB ordB soB τ hτ F hF P Q R Z hp hq hr hz hbad using
    fun k : ℕ => h (k:ℝ) (Nat.cast_nonneg k)
  let c (k : ℕ) : Trial.{u} := ⟨B k,τ k,hτ k,η n (τ k) (P k) (Q k) (R k) (Z k),norm_nonneg _⟩
  obtain ⟨K,_,hk⟩ := Trial.sequence_bound c F hF P Q R Z hp hq hr hz (fun _ => rfl)
  obtain ⟨k,hlt⟩ := exists_nat_gt K
  obtain ⟨u,hi,hf,hd⟩ := hk k
  exact (not_lt_of_ge (hd.trans (mul_le_mul_of_nonneg_right hlt.le (c k).pos))) (hbad k u hi hf)

end SynchronousBinary.Tsirelson.Rigid.LinearRepair
