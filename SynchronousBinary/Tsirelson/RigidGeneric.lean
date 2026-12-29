import SynchronousBinary.Tsirelson.RigidClassification
import SynchronousBinary.FourGenericWeights

/-! Generic admissible weights for case I of Lemma 7.1.
The relevant resonance equations are affine. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid
open MvPolynomial Filter Topology

lemma signed_ends {x u v : ℝ} (hx : x ∈ Ends u v) :
    ∃ r s : ℤ, (r = 1 ∨ r = -1) ∧ (s = 1 ∨ s = -1) ∧ x = r*u+s*v := by
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨1,1,Or.inl rfl,Or.inl rfl,by simp⟩
  · exact ⟨-1,-1,Or.inr rfl,Or.inr rfl,by push_cast; ring⟩
  · exact ⟨1,-1,Or.inl rfl,Or.inr rfl,by push_cast; ring⟩
  · exact ⟨-1,1,Or.inr rfl,Or.inl rfl,by push_cast; ring⟩

lemma generic_relation {t : Params} (hi : AlgebraicIndependent ℚ t)
    (n m : ℕ) (r s u v : ℤ) (h : (m:ℝ)*slope n t = r+s*t 0+u*t 1+v*t 2) :
    (m:ℝ) = size n*r ∧ (m:ℝ) = size n*s ∧ (m:ℝ) = size n*u ∧ -(m:ℝ) = size n*v := by
  let P : MvPolynomial (Fin 3) ℚ := (m: MvPolynomial (Fin 3) ℚ) * (1+X 0+X 1-X 2)
    - ((2*n+1:ℕ) : MvPolynomial (Fin 3) ℚ) * ((r : MvPolynomial (Fin 3) ℚ)+
      (s : MvPolynomial (Fin 3) ℚ)*X 0+(u : MvPolynomial (Fin 3) ℚ)*X 1+
      (v : MvPolynomial (Fin 3) ℚ)*X 2)
  have he (y : Params) : aeval y P =
      (m:ℝ)*(1+y 0+y 1-y 2) - size n*(r+s*y 0+u*y 1+v*y 2) := by
    simp [P,size]
  have hp : P = 0 := by
    apply (algebraicIndependent_iff.mp hi)
    rw [he]
    have heq := congrArg (size n * ·) h
    rw [slope,mul_left_comm (size n),mul_div_cancel₀ _ (size_pos n).ne'] at heq
    exact sub_eq_zero.mpr heq
  have hall (y : Params) :
      (m:ℝ)*(1+y 0+y 1-y 2) = size n*(r+s*y 0+u*y 1+v*y 2) := by
    apply sub_eq_zero.mp
    rw [← he,hp,map_zero]
  have h₀ := hall 0
  have h₁ := hall ![1,0,0]
  have h₂ := hall ![0,1,0]
  have h₃ := hall ![0,0,1]
  simp at h₀ h₁ h₂ h₃
  have h₄ := congrArg (size n * ·) (h₃.resolve_left (size_pos n).ne')
  exact ⟨h₀,by linarith,by linarith,by linarith⟩

def Admissible {n : ℕ} (p : Weights n) : Prop :=
  NoSame (Ends p.u p.v) p.b ∧ NoSame (Ends p.w p.z) p.b ∧
  Mixed (Ends p.u p.v) (Ends p.w p.z) (p.u+p.v) p.b n ∧ p.w+p.sign*p.z ≠ 0

theorem generic_nonresonant {t : Params} (hi : AlgebraicIndependent ℚ t) (n : ℕ) :
    NoSame (Ends 1 (t 0)) (slope n t) ∧ NoSame (Ends (t 1) (t 2)) (slope n t) ∧
      Mixed (Ends 1 (t 0)) (Ends (t 1) (t 2)) (1+t 0) (slope n t) n ∧
      t 1 + (-1)*t 2 ≠ 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro m hm _ x hx y hy he
    obtain ⟨r,s,_,_,rfl⟩ := signed_ends hx
    obtain ⟨u,v,_,_,rfl⟩ := signed_ends hy
    have h := (generic_relation hi n m (r+u) (s+v) 0 0 (by rw [he]; push_cast; ring)).2.2.1
    simp at h
    omega
  · intro m hm _ x hx y hy he
    obtain ⟨r,s,_,_,rfl⟩ := signed_ends hx
    obtain ⟨u,v,_,_,rfl⟩ := signed_ends hy
    have h := (generic_relation hi n m 0 0 (r+u) (s+v) (by rw [he]; push_cast; ring)).1
    simp at h
    omega
  · intro m hm _ x hx y hy he
    obtain ⟨r,s,hr,hs,rfl⟩ := signed_ends hx
    obtain ⟨u,v,_,_,rfl⟩ := signed_ends hy
    obtain ⟨h₁,h₂,_⟩ := generic_relation hi n m r s u v (by rw [he]; ring)
    have hp := Nat.cast_pos (α := ℝ) |>.mpr hm
    have hr' : r = 1 := hr.resolve_right (by
      intro h; rw [h] at h₁; push_cast at h₁; linarith [size_pos n])
    have hs' : s = 1 := hs.resolve_right (by
      intro h; rw [h] at h₂; push_cast at h₂; linarith [size_pos n])
    rw [hr',Int.cast_one,mul_one] at h₁
    exact ⟨Nat.cast_injective h₁,by simp [hr',hs']⟩
  · intro he
    have ht : t 1 = t 2 := by linarith
    have : (1:Fin 3) = 2 := hi.injective ht
    contradiction

theorem generic_weights (n : ℕ) :
    ∃ᶠ t : Params in 𝓝 1, ∃ p : Weights n, p.u = 1 ∧ p.v = t 0 ∧
        p.w = t 1 ∧ p.z = t 2 ∧ p.b = slope n t ∧ p.sign = -1 ∧ Admissible p := by
  have hp : ∀ᶠ t : Params in 𝓝 1, ∀ i, 0 < t i := by
    apply Filter.eventually_all.mpr
    intro i
    exact continuousAt_const.eventually_lt (continuous_apply i).continuousAt (by simp)
  have hb : ∀ᶠ t : Params in 𝓝 1, 0 < slope n t := by
    apply continuousAt_const.eventually_lt (slope_continuous n).continuousAt
    rw [slope_one]
    exact div_pos (by norm_num) (size_pos n)
  have hf : ∃ᶠ t : Params in 𝓝 1, AlgebraicIndependent ℚ t :=
    mem_closure_iff_frequently.mp (FourGraded.algebraically_independent_real_dense 3 1)
  apply (hf.and_eventually (hp.and (hb.and (nearby_interior n)))).mono
  rintro t ⟨hi,ht,h₁,h₂⟩
  have he : size n * slope n t = 1+t 0+t 1+(-1)*t 2 := by
    rw [slope,mul_div_cancel₀ _ (size_pos n).ne']; ring
  exact ⟨⟨1,t 0,t 1,t 2,slope n t,-1,by norm_num,ht 0,ht 1,ht 2,h₁,by norm_num,he,h₂⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,generic_nonresonant hi n⟩

end SynchronousBinary.Tsirelson.Rigid
