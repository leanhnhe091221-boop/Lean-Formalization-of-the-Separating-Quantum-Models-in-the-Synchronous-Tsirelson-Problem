import SynchronousBinary.Tsirelson.RigidTraceBalance

/-! Correcting a column in the linear error quotient. The trace estimate
costs O(η²), so comparison of projections only costs O(η). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 85000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid.LinearRepair
open scoped ComplexOrder
open Reduction
universe u

namespace Trial
variable (c : ℕ → Trial.{u}) {n : ℕ}

def atCoord (i : ℕ) : Sections c →⋆ₐ[ℂ] (c i).A := ev _ i

lemma unit_bound {B : Type*} [CStarAlgebra B] {V : B} (hi : star V * V = 1) :
    ‖V‖ ≤ 1 := by
  have he : ‖V‖ * ‖V‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self,hi]
    exact (IsStarProjection.one (R := B)).norm_le _
  nlinarith

def bounded (f : ∀ k, (c k).A) (h : ∀ k, ‖f k‖ ≤ 1) : Sections c :=
  ⟨f,memℓp_infty ⟨1,by rintro _ ⟨k,rfl⟩; exact h k⟩⟩

lemma q_proj {e : Target c} (h : IsStarProjection e) :
    ∃ p : Sections c, q c p = e ∧ ∀ k, IsStarProjection (p k) := by
  obtain ⟨X,hX⟩ := q_surj c e
  let Y := star X * X
  have hy : q c Y = e := by
    dsimp only [Y]
    rw [map_mul,map_star,hX,h.isSelfAdjoint.star_eq,h.isIdempotentElem.eq]
  have hz : q c (Y*Y-Y) = 0 := by
    rw [map_sub,map_mul,hy,h.isIdempotentElem.eq,sub_self]
  obtain ⟨K,hK,hk⟩ := (q_zero c _).mp hz
  choose P hp hb using fun i => (c i).good.round (Y i) (star_mul_self_nonneg (X i))
  let p := bounded c P (fun i => (hp i).norm_le _)
  have he : q c Y = q c p := by
    apply (q_eq c Y p).mpr
    refine ⟨2*K,by positivity,fun i => ?_⟩
    rw [mul_assoc]
    exact (hb i).trans (mul_le_mul_of_nonneg_left (hk i) (by norm_num))
  exact ⟨p,he.symm.trans hy,hp⟩

lemma q_unitary {e : Target c} (h : star e * e = 1) :
    ∃ u : Sections c, q c u = e ∧ ∀ k, star (u k)*u k=1 ∧ u k*star (u k)=1 := by
  obtain ⟨X,hX⟩ := q_surj c e
  have hz : q c (star X*X-1) = 0 := by
    rw [map_sub,map_mul,map_star,hX,h,map_one,sub_self]
  obtain ⟨K,hK,hk⟩ := (q_zero c _).mp hz
  choose U hi hf hb using fun i => (c i).good.polar (X i)
  let u := bounded c U (fun i => unit_bound (hi i))
  have he : q c X = q c u := (q_eq c X u).mpr ⟨K,hK,fun i => (hb i).trans (hk i)⟩
  exact ⟨u,he.symm.trans hX,fun k => ⟨hi k,hf k⟩⟩

def SqBound (f : ℕ → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ i, f i ≤ K * (c i).η^2

lemma sq_bound (x : Sections c) (hz : q c x = 0) :
    SqBound c (fun i => sq (c i).τ (x i)) := by
  obtain ⟨K,hK,hh⟩ := (q_zero c x).mp hz
  refine ⟨K^2,sq_nonneg _,fun i => ?_⟩
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hh i) _

lemma sq_sum {ι : Type*} [Fintype ι] (f : ι → ℕ → ℝ) (h : ∀ i, SqBound c (f i)) :
    SqBound c (fun k => ∑ i, f i k) := by
  choose C hc hh using h
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun _ _ => hc _),fun k => ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun _ _ => hh _ k

lemma eq_of_sq_bound (a b : Sections c) (h : SqBound c (fun i => sq (c i).τ (a i-b i))) :
    q c a = q c b := by
  obtain ⟨K,hK,hk⟩ := h
  apply (q_eq c a b).mpr
  refine ⟨Real.sqrt K,Real.sqrt_nonneg _,fun i => ?_⟩
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (c i).pos)
  rw [mul_pow,Real.sq_sqrt hK]
  exact hk i

lemma q_match_zero (E : Site n → Site n → Target c) (he : MatrixUnits E)
    (F : Site n → Site n → Sections c)
    (hf : ∀ k, Rigid.MatrixUnits (fun i j => F i j k)) :
    ∃ u : Target c, star u*u=1 ∧ u*star u=1 ∧ u*q c (F 0 0)*star u = E 0 0 := by
  obtain ⟨p,hp,hproj⟩ := q_proj c (he.proj 0)
  choose X hX using fun i => q_surj c (E i 0)
  let v (i : Site n) := X i * p
  have hv (i : Site n) : q c (v i) = E i 0 := by
    dsimp only [v]
    rw [map_mul,hX,hp,he.mul,if_pos rfl]
  have hright (i : Site n) (k : ℕ) : v i k * p k = v i k := by
    change X i k * p k * p k = _
    rw [mul_assoc,(hproj k).isIdempotentElem.eq]
    rfl
  let R := (∑ i, v i * star (v i))-1
  let L (i j : Site n) := star (v i) * v j - if i=j then p else 0
  have hr : q c R = 0 := by
    dsimp only [R]
    simp only [map_sub,map_sum,map_mul,map_star,hv,he.adj,he.mul,if_true,he.sum,map_one,sub_self]
  have hl (i j : Site n) : q c (L i j) = 0 := by
    dsimp only [L]
    rw [map_sub,map_mul,map_star,hv,hv,he.adj,he.mul]
    split <;> simp only [hp,map_zero,sub_self]
  obtain ⟨K,hK,hk⟩ := sq_bound c R hr
  obtain ⟨M,hM,hm⟩ := sq_sum c
    (fun i k => ∑ j, sq (c k).τ (L i j k)) (fun i => sq_sum c
      (fun j k => sq (c k).τ (L i j k)) (fun j => sq_bound c _ (hl i j)))
  choose U hi hu hb using fun k => (c k).good.compare (p k) (F 0 0 k)
    (hproj k) ((hf k).proj 0)
  let u := bounded c U (fun k => unit_bound (hi k))
  have hi' : star u * u = 1 := Subtype.ext (funext hi)
  have hu' : u * star u = 1 := Subtype.ext (funext hu)
  refine ⟨q c u,by rw [← map_star,← map_mul,hi',map_one],
    by rw [← map_star,← map_mul,hu',map_one],?_⟩
  rw [← map_star,← map_mul,← map_mul,← hp]
  symm
  apply eq_of_sq_bound c
  refine ⟨K+M,add_nonneg hK hM,fun k => ?_⟩
  have ht := trace_balance (c k).τ (c k).good.cyclic (hf k) (fun i => v i k)
    (hproj k) (fun i => hright i k)
  have hR : R k = (∑ i, v i k * star (v i k))-1 := by
    change atCoord c k R = _
    dsimp only [R]
    rw [map_sub,map_sum,map_one]
    simp only [map_mul,map_star]
    rfl
  have hL (i j : Site n) : L i j k = star (v i k) * v j k - if i=j then p k else 0 := by
    dsimp only [L]; split <;> rfl
  have ha := hk k
  have hd := hm k
  simp only [hR,hL] at ha hd
  rw [add_mul]
  exact (hb k).trans (ht.trans (add_le_add ha hd))

end Trial
end SynchronousBinary.Tsirelson.Rigid.LinearRepair
