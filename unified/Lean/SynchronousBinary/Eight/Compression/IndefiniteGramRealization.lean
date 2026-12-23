import SynchronousBinary.Eight.Compression.SignedOrthogonalCoordinates
import SynchronousBinary.Eight.Kernels.DefiniteKernelSubspace

noncomputable section
namespace SynchronousBinary
open scoped BigOperators

theorem gram_realization_from_signed_coordinates {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : LinearMap.BilinForm ℝ E) (hB : B.IsSymm) (m : ℕ) (ep en : Fin m → E)
    (hp : ∀ i j, B (ep i) (ep j)=(if i=j then 1 else 0))
    (hn : ∀ i j, B (en i) (en j)=(if i=j then -1 else 0))
    (hpn : ∀ i j, B (ep i) (en j)=0)
    (Q : Fin m → Fin m → ℝ) (hQ : ∀ i j, Q i j=Q j i) :
    ∃ v : Fin m → E, ∀ i j, B (v i) (v j)=Q i j := by
  classical
  have hpp (a b : Fin m → ℝ) : B (∑ k, a k • ep k) (∑ k, b k • ep k)=∑ k, a k*b k := by
    simp only [map_sum, LinearMap.sum_apply, LinearMap.BilinForm.smul_left,
      LinearMap.BilinForm.smul_right, hp]
    simp [mul_ite, mul_comm]
  have hnn (a b : Fin m → ℝ) : B (∑ k, a k • en k) (∑ k, b k • en k)= -(∑ k, a k*b k) := by
    simp only [map_sum, LinearMap.sum_apply, LinearMap.BilinForm.smul_left,
      LinearMap.BilinForm.smul_right, hn]
    simp [mul_ite, mul_comm]
  have hcross (a b : Fin m → ℝ) : B (∑ k, a k • ep k) (∑ k, b k • en k)=0 := by
    simp only [map_sum, LinearMap.sum_apply, LinearMap.BilinForm.smul_left,
      LinearMap.BilinForm.smul_right, hpn, mul_zero, Finset.sum_const_zero]
  have hreverse (a b : Fin m → ℝ) : B (∑ k, a k • en k) (∑ k, b k • ep k)=0 := by
    rw [hB.eq]
    exact hcross b a
  let cp := fun i k => (if i=k then (1:ℝ) else 0)+Q i k/4
  let cn := fun i k => (if i=k then (1:ℝ) else 0)-Q i k/4
  refine ⟨fun i => (∑ k, cp i k • ep k)+(∑ k, cn i k • en k), ?_⟩
  intro i j
  simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
    hpp, hnn, hcross, hreverse, add_zero, zero_add]
  rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ k, ((if i=k then Q j k/2 else 0)+(if j=k then Q i k/2 else 0)) := by
      apply Finset.sum_congr rfl
      intro k _
      dsimp [cp, cn]
      split_ifs <;> ring
    _ = Q i j := by simp [Finset.sum_add_distrib, hQ j i]

theorem indefinite_gram_realization {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (B : LinearMap.BilinForm ℝ E) (hB : B.IsSymm)
    (m : ℕ) (Vpos Vneg : Submodule ℝ E)
    (hdpos : m≤Module.finrank ℝ Vpos) (hdneg : m≤Module.finrank ℝ Vneg)
    (hpos : ∀ x∈Vpos, x≠0 → 0<B x x) (hneg : ∀ x∈Vneg, x≠0 → B x x<0)
    (Q : Fin m → Fin m → ℝ) (hQ : ∀ i j, Q i j=Q j i) :
    ∃ v : Fin m → E, ∀ i j, B (v i) (v j)=Q i j := by
  obtain ⟨ep, en, hp, hn, hpn⟩ :=
    exists_signed_orthogonal_coordinates B hB m Vpos Vneg hdpos hdneg hpos hneg
  exact gram_realization_from_signed_coordinates B hB m ep en hp hn hpn Q hQ

theorem constrained_gram_realization {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (B : LinearMap.BilinForm ℝ E) (hB : B.IsSymm)
    (m k : ℕ) (f : E →ₗ[ℝ] (Fin k → ℝ)) (Vpos Vneg : Submodule ℝ E)
    (hdpos : m+k≤Module.finrank ℝ Vpos) (hdneg : m+k≤Module.finrank ℝ Vneg)
    (hpos : ∀ x∈Vpos, x≠0 → 0<B x x) (hneg : ∀ x∈Vneg, x≠0 → B x x<0)
    (Q : Fin m → Fin m → ℝ) (hQ : ∀ i j, Q i j=Q j i) :
    ∃ v : Fin m → E, (∀ i, f (v i)=0) ∧ ∀ i j, B (v i) (v j)=Q i j := by
  obtain ⟨Wp, _, hWp, hdp, hpp⟩ := definite_kernel_subspace B 1 k m f Vpos hdpos
    (by simpa only [one_mul] using hpos)
  obtain ⟨Wn, _, hWn, hdn, hnn⟩ := definite_kernel_subspace B (-1) k m f Vneg hdneg
    (by intro x hx hne; have := hneg x hx hne; linarith)
  let K := LinearMap.ker f
  let P := Wp.comap K.subtype
  let N := Wn.comap K.subtype
  have hdp' : m≤Module.finrank ℝ P := by
    rw [(Submodule.comapSubtypeEquivOfLe hWp).finrank_eq]
    exact hdp
  have hdn' : m≤Module.finrank ℝ N := by
    rw [(Submodule.comapSubtypeEquivOfLe hWn).finrank_eq]
    exact hdn
  obtain ⟨v, hv⟩ := indefinite_gram_realization (B.restrict K) (hB.restrict K) m P N hdp' hdn'
    (by intro x hx hne; change 0<B x x; simpa only [one_mul] using hpp x hx (by simpa using hne))
    (by intro x hx hne; have h := hnn x hx (by simpa using hne); change B x x<0; linarith)
    Q hQ
  exact ⟨fun i => v i, fun i => (v i).property, hv⟩

end SynchronousBinary
