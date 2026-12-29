import SynchronousBinary.Tsirelson.DualReflection

/-! §16.3. The full quadratic identity on the four reflection factors
and the cubic error from replacing increments by prescribed velocities. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
noncomputable section
namespace SynchronousBinary.Tsirelson.Dual.Clusters
open scoped ComplexOrder CStarAlgebra
open Response Filter

variable {V : Type*} [CStarAlgebra V] [PartialOrder V] [StarOrderedRing V]
  (θ : V →ₚ[ℂ] ℂ)

theorem re_bound (hθ : θ 1 = 1) (x : V) : |(θ x).re| ≤ ‖x‖ := by
  have aux (z : V) : (θ z).re ≤ ‖z‖ := by
    have hz : IsSelfAdjoint (z + star z) := by simp [IsSelfAdjoint, add_comm]
    have hb := (Complex.le_def.mp (θ.apply_le_of_isSelfAdjoint _ hz)).1
    rw [Algebra.algebraMap_eq_smul_one,real_trace_smul,hθ,Complex.one_re,
      map_add,map_star,Complex.add_re,Complex.star_def,Complex.conj_re] at hb
    have hu := norm_add_le z (star z)
    rw [norm_star] at hu
    linarith
  have hn := aux (-x)
  rw [map_neg,Complex.neg_re,norm_neg] at hn
  exact abs_le.mpr ⟨by linarith,aux x⟩

omit [StarOrderedRing V] in
theorem field_pair (cyc : ∀ a b, θ (a*b) = θ (b*a))
    (s S h : V) (hs : s*s=1) (hS : S*S=1) (hc : Commute h s) :
    2 * (θ (h * (S-s))).re = -(θ (h*s*((S-s)*(S-s)))).re := by
  let d := S-s
  have hsq : d*d = -(s*d + d*s) := by
    simp only [d,sub_mul,mul_sub,hs,hS]
    abel
  have he : θ (h*s*(d*s)) = θ (h*d) := by
    rw [← mul_assoc,cyc,← mul_assoc,← mul_assoc,← hc.eq,mul_assoc h s s,hs,mul_one]
  change 2 * (θ (h*d)).re = -(θ (h*s*(d*d))).re
  rw [hsq,mul_neg,mul_add,← mul_assoc (h*s) s,mul_assoc h s s,hs,mul_one,
    map_neg,map_add,he,Complex.neg_re,Complex.add_re]
  ring

def secondValue (K : Moments (Fin 4)) (s h v : Fin 4 → V) :=
  (∑ i, ∑ j, K i j * (θ (v i * v j)).re) - ∑ i, (θ (h i * s i * (v i * v i))).re

omit [StarOrderedRing V] in
theorem objective_identity (K : Moments (Fin 4)) (hK : ∀ i j, K i j = K j i)
    (cyc : ∀ a b, θ (a*b) = θ (b*a))
    (s S h : Fin 4 → V) (L : V) (hs : Symmetries s) (hS : Symmetries S)
    (hh : ∀ i, h i = (∑ j, K i j • s j) - L) (hc : ∀ i, Commute (h i) (s i)) :
    objective K θ S = objective K θ s + (θ (L * ((∑ i, S i) - ∑ i, s i))).re +
      secondValue θ K s h (fun i => S i - s i) / 2 := by
  let d (i : Fin 4) := S i - s i
  have h₁ (i : Fin 4) : (∑ j, K i j * (θ (s j * d i)).re) =
      (θ (h i * d i)).re + (θ (L * d i)).re := by
    have ha := eq_add_of_sub_eq (hh i).symm
    rw [← Complex.add_re,← map_add,← add_mul,← ha]
    simp only [Finset.sum_mul,smul_mul_assoc,map_sum,Complex.re_sum,real_trace_smul]
  have h₂ : (∑ i, ∑ j, K i j * (θ (s i * d j)).re) =
      ∑ i, ∑ j, K i j * (θ (s j * d i)).re := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hK j i]
  have h₃ : (∑ i, ∑ j, K i j * (θ (d i * s j)).re) =
      ∑ i, ∑ j, K i j * (θ (s j * d i)).re := by
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [cyc]
  have h₄ : 2 * (∑ i, (θ (h i * d i)).re) = -∑ i, (θ (h i * s i * (d i * d i))).re := by
    rw [Finset.mul_sum,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ =>
      field_pair θ cyc _ _ _ (hs i).2 (hS i).2 (hc i)
  have h₅ : (θ (L * ((∑ i, S i) - ∑ i, s i))).re = ∑ i, (θ (L * d i)).re := by
    rw [← Finset.sum_sub_distrib,Finset.mul_sum,map_sum,Complex.re_sum]
  have h₆ : objective K θ S = objective K θ (fun i => s i + d i) := by
    simp [d]
  rw [h₆,h₅]
  change _ = _ + _ + secondValue θ K s h d / 2
  unfold objective secondValue
  simp only [mul_add,add_mul,map_add,Complex.add_re,Finset.sum_add_distrib]
  rw [h₂,h₃]
  simp_rw [h₁]
  rw [Finset.sum_add_distrib]
  linarith only [h₄]

def bilinearError (R H : ℝ) := H*(R+H)+R*H

omit [PartialOrder V] [StarOrderedRing V] in
theorem product_error {R H t : ℝ} (hR : 0 < R) (hH : 0 < H) (ht : 0 < t) (ht' : t ≤ 1)
    {d v : Fin 4 → V} (hv : ∀ i, ‖v i‖ ≤ R) (hd : ∀ i, ‖d i - t • v i‖ ≤ H*t^2)
    (i j : Fin 4) :
    ‖d i * d j - t^2 • (v i * v j)‖ ≤ bilinearError R H * t^3 := by
  have h₁ (a : Fin 4) : ‖t • v a‖ ≤ t * R := by
    rw [norm_smul,Real.norm_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_left (hv a) ht.le
  have h₂ (a : Fin 4) : ‖d a‖ ≤ (R+H)*t := by
    have h := norm_add_le (d a - t • v a) (t • v a)
    rw [sub_add_cancel] at h
    nlinarith only [h, hd a, h₁ a, mul_le_mul_of_nonneg_left
      (show t^2 ≤ t by rw [sq]; exact mul_le_of_le_one_right ht.le ht') hH.le]
  have he : d i * d j - t^2 • (v i * v j) =
      (d i - t • v i)*d j + (t • v i) * (d j - t • v j) := by
    simp only [sub_mul,mul_sub,mul_smul_comm,smul_mul_assoc,smul_smul,pow_two]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_mul_le _ _).trans
    (mul_le_mul (hd i) (h₂ j) (norm_nonneg _) (by positivity))) ((norm_mul_le _ _).trans
    (mul_le_mul (h₁ i) (hd j) (norm_nonneg _) (by positivity)))).trans ?_
  unfold bilinearError
  exact le_of_eq (by ring)

theorem objective_estimate (K : Moments (Fin 4)) (hK : ∀ i j, K i j = K j i)
    (R H : ℝ) (hR : 0 < R) (hH : 0 < H) :
    ∃ C : ℝ, ∀ {V : Type} [CStarAlgebra V] [PartialOrder V] [StarOrderedRing V]
      (θ : V →ₚ[ℂ] ℂ), θ 1 = 1 → (∀ a b, θ (a*b) = θ (b*a)) →
      ∀ (s S v h : Fin 4 → V) (L : V) (t : ℝ), 0 < t → t ≤ 1 →
        Symmetries s → Symmetries S →
        (∀ i, h i = (∑ j, K i j • s j) - L) → (∀ i, Commute (h i) (s i)) →
        (∀ i, ‖h i‖ ≤ R) → (∀ i, ‖v i‖ ≤ R) →
        (∀ i, ‖S i - s i - t • v i‖ ≤ H*t^2) →
        |objective K θ S - (objective K θ s + (θ (L * ((∑ i, S i) - ∑ i, s i))).re +
          t^2 * ((∑ i, ∑ j, K i j * (θ (v i * v j)).re) -
            ∑ i, (θ (h i * s i * (v i * v i))).re) / 2)| ≤ C*t^3 := by
  let b := bilinearError R H
  refine ⟨((∑ i, ∑ j, |K i j| * b) + (∑ _ : Fin 4, R*b))/2,?_⟩
  intro V _ _ _ θ hθ cyc s S v h L t ht ht' hs hS hh hc hhR hv hd
  let d (i) := S i - s i
  have herr (i j) : ‖d i * d j - t^2 • (v i * v j)‖ ≤ b * t^3 :=
    product_error hR hH ht ht' hv hd i j
  have hu (i) : ‖s i‖ ≤ 1 := by
    have he : ‖star (s i) * s i‖ = ‖s i‖ * ‖s i‖ := CStarRing.norm_star_mul_self
    rw [(hs i).1.star_eq, (hs i).2] at he
    obtain hV|hV := subsingleton_or_nontrivial V
    · simp [Subsingleton.elim (s i) (0:V)]
    rw [norm_one] at he
    nlinarith
  have h₁ : |(∑ i, ∑ j, K i j * (θ (d i * d j)).re) -
      t^2 * (∑ i, ∑ j, K i j * (θ (v i * v j)).re)| ≤
        (∑ i, ∑ j, |K i j| * b) * t^3 := by
    simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [mul_left_comm (t^2),← mul_sub,abs_mul,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [← real_trace_smul,← Complex.sub_re,← map_sub]
    exact (re_bound θ hθ _).trans (herr i j)
  have h₂ : |(∑ i, (θ (h i * s i * (d i * d i))).re) -
      t^2 * (∑ i, (θ (h i * s i * (v i * v i))).re)| ≤
        (∑ _ : Fin 4, R * b) * t^3 := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← real_trace_smul,← Complex.sub_re,← map_sub,← mul_smul_comm,← mul_sub,mul_assoc R b]
    refine (re_bound θ hθ _).trans ((norm_mul_le _ _).trans ?_)
    have hh' := (norm_mul_le (h i) (s i)).trans ((mul_le_of_le_one_right
      (norm_nonneg _) (hu i)).trans (hhR i))
    exact mul_le_mul hh' (herr i i) (norm_nonneg _) hR.le
  rw [objective_identity θ K hK cyc s S h L hs hS hh hc]
  change |(_ + secondValue θ K s h d / 2) - _| ≤ _
  unfold secondValue
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2]

end SynchronousBinary.Tsirelson.Dual.Clusters
