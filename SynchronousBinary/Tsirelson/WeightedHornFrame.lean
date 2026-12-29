import SynchronousBinary.Tsirelson.WeightedHornAtom

/-! A factor with a minimal projection admits a finite system of matrix
units. Each step removes a copy of the projection, with trace exactly
equal to that of the original. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn
open VonNeumannOrder VonNeumannFactor
open scoped ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (N : VonNeumannAlgebra H) (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
local notation "A" => N.toStarSubalgebra

def Frame (P Q : A) : Prop :=
  ∃ (n : ℕ) (W : Fin n → A), (∀ i, W i * P = W i) ∧
    (∀ i j, star (W i) * W j = if i = j then P else 0) ∧
    (∑ i, W i * star (W i)) = Q

theorem frame_extend {P Q V : A} (hV : star V * V = P) (hv : V * P = V)
    (hqv : Q*V = V) (hQ : IsStarProjection Q) (h : Frame N P (Q - V * star V)) :
    Frame N P Q := by
  obtain ⟨n,W,hP,hg,hs⟩ := h
  have hWV (i : Fin n) : (Q - V * star V) * W i = W i := by
    rw [← hs,Finset.sum_mul,Finset.sum_eq_single i]
    · rw [mul_assoc,hg,if_pos rfl,hP]
    · intro j _ hji
      rw [mul_assoc,hg,if_neg hji,mul_zero]
    · simp
  have hz (i : Fin n) : star V * W i = 0 := by
    have h₁ := congrArg star hqv
    rw [star_mul,hQ.isSelfAdjoint.star_eq] at h₁
    have h₂ := congrArg star hv
    have hp : IsSelfAdjoint P := hV ▸ IsSelfAdjoint.star_mul_self V
    rw [star_mul,hp.star_eq] at h₂
    rw [← hWV i,← mul_assoc,mul_sub,h₁,← mul_assoc,hV,h₂,sub_self,zero_mul]
  have hz' (i : Fin n) : star (W i) * V = 0 := by
    simpa only [star_mul,star_star,star_zero] using congrArg star (hz i)
  refine ⟨n+1,Fin.cons V W,?_,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hv
    | succ i => simpa using hP i
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [hV,hz,hz',hg,fun i : Fin n => (Fin.succ_ne_zero i).symm]
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,hs]
    abel

theorem atom_frame (hfac : IsFactor N) (ht : ∀ a b, τ (a*b) = τ (b*a))
    (hf : ∀ x, τ (star x*x) = 0 → x = 0) {P : A} (hp : Atom N P) :
    Frame N P 1 := by
  have hpos := atom_trace_pos N τ hf hp
  obtain ⟨m,hm⟩ := exists_nat_gt ((τ 1).re / (τ P).re)
  suffices h : ∀ Q : A, IsStarProjection Q → (τ Q).re < (m:ℝ) * (τ P).re → Frame N P Q from
    h 1 (IsStarProjection.one _) ((div_lt_iff₀ hpos).mp hm)
  clear hm
  induction m with
  | zero =>
    intro Q hQ h
    rw [Nat.cast_zero,zero_mul] at h
    exact False.elim (h.not_ge (τ.map_nonneg hQ.nonneg).1)
  | succ m ih =>
    intro Q hQ h
    by_cases h0 : Q = 0
    · subst Q
      exact ⟨0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,by simp⟩
    obtain ⟨V,hV0,hvi,hvf,hle,hf',hv⟩ :=
      nonzero_corner_partial_isometry N hfac Q P hQ hp.1 h0 hp.2.1
    have hV : star V * V = P := hp.2.2 _ hvi hle (by
      intro hz
      rw [hz,mul_zero] at hv
      exact hV0 hv.symm)
    have hv' : V*P = V := by rwa [← hV]
    have hqv : Q*V = V := by
      have hh : V * star V * V = V := by rwa [mul_assoc]
      have eh := (hvf.le_iff_mul_eq_right hQ).mp hf'
      calc
        Q * V = Q * (V * star V * V) := by rw [hh]
        _ = V := by rw [← mul_assoc,eh,hh]
    apply frame_extend N hV hv' hqv hQ
    apply ih _ ((hvf.le_iff_sub hQ).mp hf')
    rw [map_sub,ht V (star V),hV,Complex.sub_re]
    rw [Nat.cast_succ] at h
    linarith

end SynchronousBinary.Tsirelson.Weighted.Horn
