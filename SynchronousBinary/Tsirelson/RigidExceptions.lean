import SynchronousBinary.Tsirelson.RigidMoving

/-! A finite list of proper exceptional affine hyperplanes for family I.
The list may include extra planes. Avoiding it suffices throughout one
neighborhood of equal weights, and admissible parameters are dense there. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid
open Filter Topology
open scoped Classical

abbrev Resonance := ℕ × ℤ × ℤ × ℤ × ℤ

def proper (n : ℕ) (a : Resonance) : Prop :=
  let (m,_,s,u,v) := a
  (m:ℝ) - size n*s ≠ 0 ∨ (m:ℝ) - size n*u ≠ 0 ∨ -(m:ℝ) - size n*v ≠ 0

def exceptional (n : ℕ) : Finset Resonance := by
  let B : Finset ℤ := Finset.Icc (-2) 2
  exact ((Finset.range (8*(2*n+1)+1)) ×ˢ B ×ˢ B ×ˢ B ×ˢ B).filter (proper n)

def affine (n : ℕ) (a : Resonance) (t : Params) : ℝ :=
  let (m,r,s,u,v) := a
  (m:ℝ) - size n*r + ((m:ℝ) - size n*s)*t 0 + ((m:ℝ) - size n*u)*t 1 + (-(m:ℝ) - size n*v)*t 2

def Avoids (n : ℕ) (t : Params) := ∀ a ∈ exceptional n, affine n a t ≠ 0

lemma proper_exception {n : ℕ} {a : Resonance} (ha : a ∈ exceptional n) : proper n a :=
  (Finset.mem_filter.mp ha).2

lemma affine_zero (n : ℕ) (t : Params) (m : ℕ) (r s u v : ℤ) :
    affine n (m,r,s,u,v) t = 0 ↔ (m:ℝ)*slope n t = r+s*t 0+u*t 1+v*t 2 := by
  rw [slope,← mul_div_assoc,div_eq_iff (size_pos n).ne']
  dsimp only [affine]
  constructor <;> intro h <;> linarith only [h]

theorem avoids_dense (n : ℕ) : Dense {t : Params | Avoids n t} := by
  apply Dense.mono _ (FourGraded.algebraically_independent_real_dense 3)
  intro t ht
  change AlgebraicIndependent ℚ t at ht
  rintro ⟨m,r,s,u,v⟩ ha hz
  have hp := proper_exception ha
  obtain ⟨_,hs,hu,hv⟩ := generic_relation ht n m r s u v ((affine_zero _ _ _ _ _ _ _).mp hz)
  exact hp.elim (fun h => h (sub_eq_zero.mpr hs))
    (fun h => h.elim (fun h => h (sub_eq_zero.mpr hu)) (fun h => h (sub_eq_zero.mpr hv)))

variable {n : ℕ} {t : Params}

lemma Avoids.relation (h : Avoids n t)
    (m : ℕ) (hm : m ≤ 8*(2*n+1)) (r s u v : ℤ)
    (hr : -2 ≤ r ∧ r ≤ 2) (hs : -2 ≤ s ∧ s ≤ 2)
    (hu : -2 ≤ u ∧ u ≤ 2) (hv : -2 ≤ v ∧ v ≤ 2)
    (he : (m:ℝ)*slope n t = r+s*t 0+u*t 1+v*t 2) :
    (m:ℝ) = size n*r ∧ (m:ℝ) = size n*s ∧ (m:ℝ) = size n*u ∧ -(m:ℝ) = size n*v := by
  have hz := (affine_zero _ _ _ _ _ _ _).mpr he
  have hp : ¬ proper n (m,r,s,u,v) := by
    intro hp
    apply h _ _ hz
    apply Finset.mem_filter.mpr
    refine ⟨?_,hp⟩
    simp only [Finset.mem_product,Finset.mem_range,Finset.mem_Icc,Nat.lt_succ_iff]
    exact ⟨hm,hr,hs,hu,hv⟩
  simp only [proper,not_or,not_not,sub_eq_zero] at hp
  refine ⟨?_,hp⟩
  simp only [affine,sub_eq_zero.mpr hp.1,sub_eq_zero.mpr hp.2.1,sub_eq_zero.mpr hp.2.2,
    zero_mul,add_zero,sub_eq_zero] at hz
  exact hz

lemma ends_bound {x u v : ℝ} (hx : x ∈ Ends u v)
    (hu : 0 < u ∧ u < 2) (hv : 0 < v ∧ v < 2) : x ≤ 4 := by
  rcases hx with rfl | rfl | rfl | rfl <;> linarith

theorem avoids_nonresonant (h : Avoids n t)
    (ht : ∀ i, 0 < t i ∧ t i < 2) (hb : 1/size n < slope n t) :
    NoSame (Ends 1 (t 0)) (slope n t) ∧ NoSame (Ends (t 1) (t 2)) (slope n t) ∧
      Mixed (Ends 1 (t 0)) (Ends (t 1) (t 2)) (1+t 0) (slope n t) n ∧
      t 1 + (-1)*t 2 ≠ 0 := by
  have cap {m : ℕ} {x y : ℝ} (he : (m:ℝ)*slope n t = x+y) (hx : x≤4) (hy : y≤4) :
      m ≤ 8*(2*n+1) := by
    have h₀ := mul_le_mul_of_nonneg_left hb.le (Nat.cast_nonneg (α:=ℝ) m)
    rw [← mul_div_assoc,mul_one,he,div_le_iff₀ (size_pos n)] at h₀
    have h₁ := h₀.trans (mul_le_mul_of_nonneg_right (show x+y≤8 by linarith) (size_pos n).le)
    unfold size at h₁
    exact_mod_cast h₁
  have left {x : ℝ} (he : x ∈ Ends 1 (t 0)) : x ≤ 4 := ends_bound he (by norm_num) (ht 0)
  have right {x : ℝ} (he : x ∈ Ends (t 1) (t 2)) : x ≤ 4 := ends_bound he (ht 1) (ht 2)
  refine ⟨?_,?_,?_,?_⟩
  · intro m hm _ x hx y hy he
    have hc := cap he (left hx) (left hy)
    obtain ⟨r,s,hr,hs,rfl⟩ := signed_ends hx
    obtain ⟨u,v,hu,hv,rfl⟩ := signed_ends hy
    have h := (h.relation m hc (r+u) (s+v) 0 0 (by omega) (by omega) (by omega) (by omega)
      (by rw [he]; push_cast; ring)).2.2.1
    simp at h
    omega
  · intro m hm _ x hx y hy he
    have hc := cap he (right hx) (right hy)
    obtain ⟨r,s,hr,hs,rfl⟩ := signed_ends hx
    obtain ⟨u,v,hu,hv,rfl⟩ := signed_ends hy
    have h := (h.relation m hc 0 0 (r+u) (s+v) (by omega) (by omega) (by omega) (by omega)
      (by rw [he]; push_cast; ring)).1
    simp at h
    omega
  · intro m hm _ x hx y hy he
    have hc := cap he (left hx) (right hy)
    obtain ⟨r,s,hr,hs,rfl⟩ := signed_ends hx
    obtain ⟨u,v,hu,hv,rfl⟩ := signed_ends hy
    obtain ⟨h₁,h₂,_⟩ := h.relation m hc r s u v (by omega) (by omega) (by omega) (by omega)
      (by rw [he]; ring)
    have hp := Nat.cast_pos (α := ℝ) |>.mpr hm
    have hr' : r = 1 := hr.resolve_right (by
      intro h; rw [h] at h₁; push_cast at h₁; linarith [size_pos n])
    have hs' : s = 1 := hs.resolve_right (by
      intro h; rw [h] at h₂; push_cast at h₂; linarith [size_pos n])
    rw [hr',Int.cast_one,mul_one] at h₁
    exact ⟨Nat.cast_injective h₁,by simp [hr',hs']⟩
  · intro he
    have hh := (h.relation 0 (by omega) 0 0 1 (-1) (by omega) (by omega) (by omega) (by omega)
      (by push_cast; linarith)).2.2.1
    push_cast at hh
    linarith [size_pos n]

theorem caseI_parameters (n : ℕ) :
    ∀ᶠ t : Params in 𝓝 1, Avoids n t → ∃ p : Weights n, p.u = 1 ∧ p.v = t 0 ∧
        p.w = t 1 ∧ p.z = t 2 ∧ p.b = slope n t ∧ p.sign = -1 ∧ Admissible p := by
  have hp : ∀ᶠ t : Params in 𝓝 1, ∀ i, 0 < t i ∧ t i < 2 := by
    apply Filter.eventually_all.mpr
    intro i
    exact (continuousAt_const.eventually_lt (continuous_apply i).continuousAt (by simp)).and
      ((continuous_apply i).continuousAt.eventually_lt continuousAt_const (by simp))
  have hb : ∀ᶠ t : Params in 𝓝 1, 1/size n < slope n t := by
    apply continuousAt_const.eventually_lt (slope_continuous n).continuousAt
    rw [slope_one]
    exact div_lt_div_of_pos_right (by norm_num) (size_pos n)
  filter_upwards [hp,hb,nearby_interior n] with t ht h₁ h₂ h
  have he : size n * slope n t = 1+t 0+t 1+(-1)*t 2 := by
    rw [slope,mul_div_cancel₀ _ (size_pos n).ne']; ring
  exact ⟨⟨1,t 0,t 1,t 2,slope n t,-1,by norm_num,(ht 0).1,(ht 1).1,(ht 2).1,
    (div_pos zero_lt_one (size_pos n)).trans h₁,by norm_num,he,h₂⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,avoids_nonresonant h ht h₁⟩

end SynchronousBinary.Tsirelson.Rigid
