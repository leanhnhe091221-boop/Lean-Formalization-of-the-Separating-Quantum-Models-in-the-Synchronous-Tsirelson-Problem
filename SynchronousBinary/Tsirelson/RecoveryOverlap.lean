import SynchronousBinary.POVMProjectionBlocks
import SynchronousBinary.ProjectionTraceIdentities
import SynchronousBinary.Tsirelson.RecoveryMoments

/-!
# Encoding and recovery of common spectral projections, Proposition 6.1

The two lists of spectral points are related by an affine contraction inside
each group. This yields an explicit dual bound for the overlap problem with
a strictly positive penalty at every off-diagonal entry.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Tsirelson.Recovery
open scoped ComplexOrder
open Finset

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {m : ℕ} [NeZero m]

/-- Positive effects obtained by repeating each outcome and dividing by
the number of copies. -/
def repeatEffects (T : Fin m → A) (u : Fin m × Fin m) : A :=
  (((m : ℝ)⁻¹ : ℝ) : ℂ) • T u.1

/-- Equation (6.1). The sums over the diagonal entries are the amplified
trace multiplied by the dimension of the physical factor. -/
theorem repeat_projection (τ : A →ₚ[ℂ] ℂ) (hn : τ 1 = 1)
    (ht : ∀ a b, τ (a*b) = τ (b*a)) (T : Fin m → A)
    (hp : ∀ i, 0 ≤ T i) (hs : ∑ i, T i = 1) :
    let V := repeatEffects T
    let G := povmBlockProjection V
    (∀ u, 0 ≤ V u) ∧ ∑ u, V u = 1 ∧ IsStarProjection G ∧
    ∑ u, τ (G u u) = 1 ∧
    ∀ u v, (∑ w, τ ((Matrix.single u u 1 * G * Matrix.single v v 1 * G : Matrix (Fin m × Fin m) (Fin m × Fin m) A) w w)).re =
      copies (fun i j => (τ (T i * T j)).re) u v := by
  let V := repeatEffects T
  let G := povmBlockProjection V
  have hV (u : Fin m × Fin m) : 0 ≤ V u :=
    smul_nonneg (Complex.nonneg_iff.mpr
      ⟨inv_nonneg.mpr (Nat.cast_nonneg m), by simp⟩) (hp u.1)
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hsum : ∑ u, V u = 1 := by
    simp only [V, repeatEffects, Fintype.sum_prod_type, sum_const, card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Complex.ofReal_inv,
      Complex.ofReal_natCast, mul_inv_cancel₀ hm, one_smul, hs]
  have hg : IsStarProjection G := povmBlockProjection_isProjection V hV hsum
  refine ⟨hV,hsum,hg,povmBlockProjection_trace τ hn V hV hsum,?_⟩
  intro u v
  have hid : G v u = star (G u v) := by
    have he : G.conjTranspose = G := hg.isSelfAdjoint
    exact (congrFun (congrFun he v) u).symm
  have hpair := coordinate_trace_pairing τ.toLinearMap.toAddMonoidHom G u v
  change (∑ w, τ ((Matrix.single u u 1 * G * Matrix.single v v 1 * G : Matrix (Fin m × Fin m) (Fin m × Fin m) A) w w)) =
    τ (G u v * G v u) at hpair
  rw [hpair,hid,ht]
  have hblock : τ (star (G u v) * G u v) = τ (V u * V v) :=
    povmBlockProjection_pairing τ ht V hV u v
  rw [hblock]
  simp only [V, repeatEffects, copies, smul_mul_assoc, mul_smul_comm, smul_smul,
    map_smul, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, div_eq_mul_inv, ← inv_pow]
  ring


/-- The spectral lists on the repeated outcome set. -/
def spectralList (s : Fin m → ℝ) (δ : ℝ) (u : Fin m × Fin m) : ℝ :=
  (u.1.val : ℝ) + δ * s u.2

omit [NeZero m] in
private theorem index_le {i j : Fin m} (h : i < j) : (i.val : ℝ) + 1 ≤ j.val := by
  exact_mod_cast (show i.val + 1 ≤ j.val from h)

omit [NeZero m] in
theorem spectralList_injective {s : Fin m → ℝ} (hs : StrictMono s)
    (hlo : ∀ k, 0 < s k) (hhi : ∀ k, s k ≤ 1/2) :
    Function.Injective (spectralList s 1) := by
  intro u v h
  simp only [spectralList, one_mul] at h
  have he : u.1 = v.1 := by
    rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
    · linarith [index_le hlt, hlo v.2, hhi u.2]
    · exact heq
    · linarith [index_le hgt, hlo u.2, hhi v.2]
  rw [he] at h
  exact Prod.ext he (hs.injective (add_left_cancel h))

/-- Dual weights for the two lists of spectral points. -/
def firstPrice (s : Fin m → ℝ) (δ : ℝ) (u : Fin m × Fin m) : ℝ :=
  (δ / 2) * spectralList s 1 u ^ 2 +
    (1 - δ) * ((u.1.val : ℝ) * spectralList s 1 u - (u.1.val : ℝ)^2 / 2)

def secondPrice (s : Fin m → ℝ) (δ : ℝ) (u : Fin m × Fin m) : ℝ :=
  (δ / 2) * spectralList s 1 u ^ 2 + (1 - δ) * (u.1.val : ℝ)^2 / 2

omit [NeZero m] in
theorem spectral_gap {s : Fin m → ℝ} (hlo : ∀ k, 0 < s k) (hhi : ∀ k, s k ≤ 1/2)
    {δ : ℝ} (hd : δ ≤ 1) (u v : Fin m × Fin m) :
    δ / 2 * (spectralList s 1 u - spectralList s 1 v)^2 ≤
      firstPrice s δ u + secondPrice s δ v - spectralList s 1 u * spectralList s δ v := by
  have haux : 0 ≤ ((u.1.val : ℝ) - v.1.val) * (((u.1.val : ℝ) - v.1.val)/2 + s u.2) := by
    rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [index_le hlt])
        (by linarith [index_le hlt, hhi u.2])
    · rw [heq, sub_self, zero_mul]
    · exact mul_nonneg (by linarith [index_le hgt]) (by linarith [index_le hgt, hlo u.2])
  unfold firstPrice secondPrice spectralList
  linarith only [mul_nonneg (sub_nonneg.mpr hd) haux]

omit [NeZero m] in
theorem price_diagonal (s : Fin m → ℝ) (δ : ℝ) (u : Fin m × Fin m) :
    firstPrice s δ u + secondPrice s δ u = spectralList s 1 u * spectralList s δ u := by
  unfold firstPrice secondPrice spectralList
  ring


omit [NeZero m] in
/-- Strict rearrangement for an overlap matrix with equal marginals.
Uniform mass is a special case. Equality pins down every diagonal entry. -/
theorem overlap_bound {s : Fin m → ℝ} (hs : StrictMono s)
    (hlo : ∀ k, 0 < s k) (hhi : ∀ k, s k ≤ 1/2)
    {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1)
    (W : (Fin m × Fin m) → (Fin m × Fin m) → ℝ) (μ : (Fin m × Fin m) → ℝ)
    (hw : ∀ u v, 0 ≤ W u v) (hr : ∀ u, ∑ v, W u v = μ u)
    (hc : ∀ v, ∑ u, W u v = μ v) :
    let value := ∑ u, ∑ v, spectralList s 1 u * spectralList s δ v * W u v
    let aligned := ∑ u, spectralList s 1 u * spectralList s δ u * μ u
    value ≤ aligned ∧ (aligned ≤ value → ∀ u, W u u = μ u) := by
  let g := fun u v => (firstPrice s δ u + secondPrice s δ v -
    spectralList s 1 u * spectralList s δ v) * W u v
  have hg (u v) : 0 ≤ g u v :=
    mul_nonneg (le_trans (mul_nonneg (by positivity) (sq_nonneg _))
      (spectral_gap hlo hhi hd u v)) (hw u v)
  have hid : (∑ u, ∑ v, g u v) = (∑ u, spectralList s 1 u * spectralList s δ u * μ u) -
      (∑ u, ∑ v, spectralList s 1 u * spectralList s δ v * W u v) := by
    simp only [g, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib]
    congr 1
    rw [sum_comm (f := fun u v => secondPrice s δ v * W u v)]
    simp only [← mul_sum, hc, hr, ← sum_add_distrib, ← add_mul, price_diagonal]
  have hnon : 0 ≤ ∑ u, ∑ v, g u v := sum_nonneg (fun u _ => sum_nonneg (fun v _ => hg u v))
  refine ⟨sub_nonneg.mp (hid ▸ hnon), ?_⟩
  intro he u
  have hz : ∑ u, ∑ v, g u v = 0 := le_antisymm (hid.le.trans (sub_nonpos.mpr he)) hnon
  have hrow := (sum_eq_zero_iff_of_nonneg (fun u _ =>
    sum_nonneg (fun v _ => hg u v))).mp hz u (mem_univ u)
  rw [← hr u]
  symm
  refine sum_eq_single_of_mem u (mem_univ u) fun v _ hv => ?_
  have hterm := (sum_eq_zero_iff_of_nonneg (fun v _ => hg u v)).mp hrow v (mem_univ v)
  have hdiff : spectralList s 1 u - spectralList s 1 v ≠ 0 :=
    sub_ne_zero.mpr ((spectralList_injective hs hlo hhi).ne (Ne.symm hv))
  have hpos := lt_of_lt_of_le (mul_pos (half_pos hδ) (sq_pos_of_ne_zero hdiff))
    (spectral_gap hlo hhi hd u v)
  exact (mul_eq_zero.mp hterm).resolve_left hpos.ne'


variable {ι : Type*} [Fintype ι]

/-- Spectral synthesis in the tracial algebra. -/
def spectralSum (x : ι → ℝ) (P : ι → A) := ∑ u, (x u : ℂ) • P u

omit [StarOrderedRing A] in
theorem trace_spectralSum (τ : A →ₚ[ℂ] ℂ) (x y : ι → ℝ) (P Q : ι → A) :
    (τ (spectralSum x P * spectralSum y Q)).re =
      ∑ u, ∑ v, x u * y v * (τ (P u * Q v)).re := by
  unfold spectralSum
  rw [sum_mul, map_sum, Complex.re_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum, map_sum, Complex.re_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, map_smul]
  simp only [smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]

private theorem zero_of_real_square (τ : A →ₚ[ℂ] ℂ)
    (hf : ∀ x, τ (star x * x) = 0 → x = 0)
    (x : A) (h : (τ (star x * x)).re = 0) : x = 0 :=
  hf x (Complex.ext h (Complex.nonneg_iff.mp (τ.map_nonneg (star_mul_self_nonneg x))).2.symm)

omit [NeZero m] in
/-- With fixed spectral lists and common multiplicities, the tracial pairing
is maximized by identifying the spectral projections, uniquely for a faithful trace. -/
theorem spectral_alignment (τ : A →ₚ[ℂ] ℂ)
    (ht : ∀ a b, τ (a*b) = τ (b*a)) (hf : ∀ x, τ (star x * x) = 0 → x = 0)
    {s : Fin m → ℝ} (hs : StrictMono s) (hlo : ∀ k, 0 < s k) (hhi : ∀ k, s k ≤ 1/2)
    {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1)
    (P Q : (Fin m × Fin m) → A) (hp : ∀ u, IsStarProjection (P u))
    (hq : ∀ u, IsStarProjection (Q u)) (hps : ∑ u, P u = 1) (hqs : ∑ u, Q u = 1)
    (hm : ∀ u, (τ (P u)).re = (τ (Q u)).re) :
    let X := spectralSum (spectralList s 1) P
    let Y := spectralSum (spectralList s δ) Q
    let aligned := ∑ u, spectralList s 1 u * spectralList s δ u * (τ (P u)).re
    (τ (X * Y)).re ≤ aligned ∧ (aligned ≤ (τ (X * Y)).re → P = Q) := by
  let W := fun u v => (τ (P u * Q v)).re
  have hw (u v) : 0 ≤ W u v := by
    have hsquare := OperatorTrace.projection_product_square_trace
      τ.toLinearMap.toAddMonoidHom ht (P u) (Q v) (hp u) (hq v)
    change τ (star (P u * Q v) * (P u * Q v)) = τ (P u * Q v) at hsquare
    unfold W
    rw [← hsquare]
    exact (Complex.nonneg_iff.mp (τ.map_nonneg (star_mul_self_nonneg _))).1
  have hr (u) : ∑ v, W u v = (τ (P u)).re := by
    simp only [W, ← Complex.re_sum, ← map_sum, ← mul_sum, hqs, mul_one]
  have hc (v) : ∑ u, W u v = (τ (P v)).re := by
    simp only [W, ← Complex.re_sum, ← map_sum, ← sum_mul, hps, one_mul, hm v]
  obtain ⟨hb,he⟩ := overlap_bound hs hlo hhi hδ hd W _ hw hr hc
  dsimp only
  rw [trace_spectralSum]
  refine ⟨hb,fun h => funext fun u => ?_⟩
  apply sub_eq_zero.mp
  apply zero_of_real_square τ hf
  have hdiag : (τ (P u * Q u)).re = (τ (P u)).re := he h u
  rw [star_sub, (hp u).isSelfAdjoint.star_eq, (hq u).isSelfAdjoint.star_eq,
    sub_mul, mul_sub, mul_sub, (hp u).isIdempotentElem.eq, (hq u).isIdempotentElem.eq]
  simp only [map_sub, Complex.sub_re, ht (Q u) (P u), hdiag, hm u, sub_self]


omit [NeZero m] in
/-- The score bound furnished by Theorem 5.1 for the laws in (6.2) forces
both perturbations to hold exactly, with a common spectral family. -/
theorem perturbations_of_score (τ : A →ₚ[ℂ] ℂ)
    (ht : ∀ a b, τ (a*b) = τ (b*a)) (hf : ∀ x, τ (star x * x) = 0 → x = 0)
    {s : Fin m → ℝ} (hs : StrictMono s) (hlo : ∀ k, 0 < s k) (hhi : ∀ k, s k ≤ 1/2)
    {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1)
    (P Q : (Fin m × Fin m) → A) (hp : ∀ u, IsStarProjection (P u))
    (hq : ∀ u, IsStarProjection (Q u)) (hps : ∑ u, P u = 1) (hqs : ∑ u, Q u = 1)
    (hm : ∀ u, (τ (P u)).re = (τ (Q u)).re)
    (G U W : A) (t : ℝ) {c : ℝ} (hc : 0 < c) :
    let X := spectralSum (spectralList s 1) P
    let Y := spectralSum (spectralList s δ) Q
    let R := U - (X + (t : ℂ) • G)
    let S := W - (Y - (t : ℂ) • G)
    let aligned := ∑ u, spectralList s 1 u * spectralList s δ u * (τ (P u)).re
    (τ (star R * R)).re + (τ (star S * S)).re - c * (τ (X * Y)).re ≤ -c * aligned →
      P = Q ∧ U = X + (t : ℂ) • G ∧ W = Y - (t : ℂ) • G := by
  intro X Y R S aligned hb
  have hr : 0 ≤ (τ (star R * R)).re :=
    (Complex.nonneg_iff.mp (τ.map_nonneg (star_mul_self_nonneg R))).1
  have hs' : 0 ≤ (τ (star S * S)).re :=
    (Complex.nonneg_iff.mp (τ.map_nonneg (star_mul_self_nonneg S))).1
  have ha := spectral_alignment τ ht hf hs hlo hhi hδ hd P Q hp hq hps hqs hm
  have h₁ : (τ (X * Y)).re ≤ aligned := ha.1
  have h₂ : c * aligned ≤ c * (τ (X * Y)).re := by linarith only [hr, hs', hb]
  have h₃ := mul_le_mul_of_nonneg_left h₁ hc.le
  refine ⟨ha.2 (le_of_mul_le_mul_left h₂ hc), ?_, ?_⟩
  · exact sub_eq_zero.mp (zero_of_real_square τ hf R (by linarith only [hr, hs', hb, h₃]))
  · exact sub_eq_zero.mp (zero_of_real_square τ hf S (by linarith only [hr, hs', hb, h₃]))

end SynchronousBinary.Tsirelson.Recovery
