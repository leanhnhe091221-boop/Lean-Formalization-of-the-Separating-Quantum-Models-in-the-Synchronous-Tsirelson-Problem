import SynchronousBinary.Tsirelson.WordGeneratorSpectralAction

/-! A spectral projector is recovered by successive linear factors of
the interpolation polynomial. This argument never normalizes or chooses
signs of the real eigenvectors. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Rotation
open Matrix Rigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {n : ℕ} {L : Subfield ℝ} {σ : L ≃ₐ[ℚ] L}
    {K U : Rigid.Mat n} {r : Site n → ℝ}

private def filtered (U : Rigid.Mat n) (r : Site n → ℝ)
    (f : Equiv.Perm (Site n)) (a : Site n) (s : Finset (Site n)) : Rigid.Mat n :=
  U * diagonal (fun i => ∏ j ∈ s, (r i - r (f j))/(r (f a) - r (f j))) * Uᵀ

private lemma filtered_empty (hu : U * Uᵀ = 1)
    (f : Equiv.Perm (Site n)) (a : Site n) :
    filtered U r f a ∅ = 1 := by
  simp [filtered,hu]

private lemma filtered_insert (hd : K * U = U * diagonal r)
    (f : Equiv.Perm (Site n)) (a i : Site n) (s : Finset (Site n)) (hi : i ∉ s) :
    filtered U r f a (insert i s) =
      (r (f a)-r (f i))⁻¹ • ((K - r (f i) • 1) * filtered U r f a s) := by
  have he : (K - r (f i) • 1) * U =
      U * diagonal (fun k => r k - r (f i)) := by
    rw [sub_mul,hd,smul_mul_assoc,one_mul]
    ext k l
    simp [Matrix.sub_apply,mul_diagonal,mul_sub,mul_comm]
  rw [filtered,filtered]
  conv_rhs =>
    rw [← mul_assoc,← mul_assoc,he,mul_assoc U,diagonal_mul_diagonal,
      ← smul_mul_assoc,← mul_smul_comm]
  congr 2
  ext k l
  simp only [Matrix.smul_apply,smul_eq_mul,diagonal_apply,Finset.prod_insert hi]
  split <;> ring

private lemma filtered_all (hr : Function.Injective r) (f : Equiv.Perm (Site n))
    (a : Site n) :
    filtered U r f a (Finset.univ.erase a) = rot U (f a) (f a) := by
  rw [filtered,rot]
  congr 2
  ext i j
  rw [diagonal_apply,unitAt,single_apply]
  by_cases hij : i = j
  · subst j
    simp only [if_true,and_self]
    by_cases hi : f a = i
    · subst i
      rw [if_pos rfl]
      exact Finset.prod_eq_one fun k hk =>
        div_self (sub_ne_zero.mpr (hr.ne (f.injective.ne (Finset.mem_erase.mp hk).1.symm)))
    rw [if_neg hi]
    obtain ⟨k,rfl⟩ := f.surjective i
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun h => hi (by rw [h]),Finset.mem_univ k⟩)
    simp
  rw [if_neg hij,if_neg (fun h => hij (h.1.symm.trans h.2))]

theorem carries_projector {D V : Rigid.Mat n} {s : Site n → ℝ}
    (hr : Function.Injective r) (hs : Function.Injective s)
    (hu : U * Uᵀ = 1) (hv : V * Vᵀ = 1)
    (hd : K * U = U * diagonal r) (he : D * V = V * diagonal s)
    (π : Equiv.Perm (Site n)) (hK : CarriesMat σ K D)
    (ha : ∀ i, Carries σ (r i) (s (π i))) (a : Site n) :
    CarriesMat σ (rot U a a) (rot V (π a) (π a)) := by
  have h (t : Finset (Site n)) :
      CarriesMat σ (filtered U r 1 a t) (filtered V s π a t) := by
    induction t using Finset.induction_on with
    | empty =>
      rw [filtered_empty hu,filtered_empty hv]
      exact CarriesMat.one σ
    | @insert i t hi ih =>
      rw [filtered_insert hd _ _ _ _ hi,filtered_insert he _ _ _ _ hi]
      exact CarriesMat.smul ((ha a).sub (ha i)).inv
        ((hK.sub (CarriesMat.smul (ha i) (CarriesMat.one σ))).mul ih)
  simpa only [filtered_all hr,filtered_all hs,Equiv.Perm.one_apply] using
    h (Finset.univ.erase a)

end SynchronousBinary.Tsirelson.Word.Rotation
