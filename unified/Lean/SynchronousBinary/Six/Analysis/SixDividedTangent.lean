import SynchronousBinary.Six.Analysis.SixFamilyComparison

/-! From the squared divided differences in `eq:family` to finite tangent tests.
Auxiliary projection rows have weight `ρw`; after division by `ρ` the unwanted
interactions disappear. Old-old pairs use the two-resolvent divided difference.
Coincident sites are split *only before taking the limit*. -/
noncomputable section
namespace SynchronousBinary.Six
open Filter Set
open scoped Topology ComplexOrder
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

def resCoeff (s x : ℝ) : ℝ := (s-x)⁻¹

def tangentCoeff (z l m x : ℝ) := l*resCoeff z x-m*(resCoeff z x)^2

private def oldSlope (s d : K → ℝ) (x : ℝ) := ∑ k, d k * resCoeff (s k) x
def oldPair (s d : K → ℝ) (x y : ℝ) := ∑ k, d k * resCoeff (s k) x * resCoeff (s k) y

private lemma slope_diff (s d : K → ℝ) {x y : ℝ} (h : x ≠ y)
    (hx : ∀ k, s k ≠ x) (hy : ∀ k, s k ≠ y) :
    (oldSlope s d x-oldSlope s d y)/(x-y) = oldPair s d x y := by
  simp only [oldSlope, oldPair, ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl; intro k _
  unfold resCoeff; field_simp [sub_ne_zero.mpr h, sub_ne_zero.mpr (hx k), sub_ne_zero.mpr (hy k)]; ring

/-- Symmetric ordered-pair representation; the diagonal contribution to each
prescribed curve square is charged to the marginal. -/
def tangentWeights [DecidableEq I] (x t a : I → ℝ) (z l m w c : J → ℝ) (s d : K → ℝ) : Weights (I ⊕ J) :=
  ⟨fun i j => match i,j with
    | .inl i,.inl j => if i=j then 0 else t i*t j*oldPair s d (x i) (x j)
    | .inl i,.inr j | .inr j,.inl i => 1/2*w j*t i*tangentCoeff (z j) (l j) (m j) (x i)
    | .inr _,.inr _ => 0,
   Sum.elim (fun i => a i+t i^2*oldPair s d (x i) (x i)) (fun j => w j*c j)⟩

private def scaledWeights [DecidableEq I] (x t a : I → ℝ) (z l m w c : J → ℝ) (s d : K → ℝ)
    (ρ : ℝ) : Weights (I ⊕ J) :=
  ⟨fun i j => match i,j with
    | .inl i,.inl j => if i=j then 0 else t i*t j*oldPair s d (x i) (x j)
    | .inl i,.inr j | .inr j,.inl i => 1/2*w j*t i*(tangentCoeff (z j) (l j) (m j) (x i)
                      - 2*ρ*oldSlope s d (x i)*resCoeff (z j) (x i))
    | .inr i,.inr j => ρ * (dividedWeights z w (fun k => l k/2) (fun k => Real.sqrt (-m k)) c).1 i j,
   (tangentWeights x t a z l m w c s d).2⟩

omit [Fintype I] [Fintype J] in
private lemma scaled_eq [DecidableEq I] (x t a : I → ℝ) (z l m w c : J → ℝ) (s d : K → ℝ)
    (hm : ∀ j, m j ≤ 0) (hinj : Function.Injective (Sum.elim x z)) (hs : ∀ k i, s k ≠ x i)
    {ρ : ℝ} (hr : ρ ≠ 0) : scaledWeights x t a z l m w c s d ρ = ρ⁻¹ •
      dividedWeights (Sum.elim x z) (Sum.elim t (fun j => ρ*w j))
        (Sum.elim (fun i => ρ*oldSlope s d (x i)) (fun j => l j/2))
        (Sum.elim (fun _ => 0) (fun j => Real.sqrt (-m j)))
        (fun i => ρ*(tangentWeights x t a z l m w c s d).2 i) := by
  apply Prod.ext
  · funext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        by_cases hij : i=j
        · subst j; simp [scaledWeights, dividedWeights]
        · have hne : x i ≠ x j := fun e => hij (Sum.inl.inj (hinj (a₁ := .inl i) (a₂ := .inl j) e))
          simp only [scaledWeights, dividedWeights, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
            Sum.elim_inl, if_neg hij, sub_self, zero_div, zero_pow (by decide : 2 ≠ 0), add_zero,
            ← mul_sub, mul_div_assoc, slope_diff s d hne (hs · _) (hs · _)]
          field_simp
      | inr j =>
        have hne : z j ≠ x i := fun e => Sum.inr_ne_inl (hinj (a₁ := .inr j) (a₂ := .inl i) e)
        have hz : Real.sqrt (-m j)^2 = -m j := Real.sq_sqrt (neg_nonneg.mpr (hm j))
        simp only [scaledWeights, dividedWeights, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
          Sum.elim_inl, Sum.elim_inr, zero_sub, div_pow, neg_sq, hz, tangentCoeff, resCoeff]
        field_simp [sub_ne_zero.mpr hne, sub_ne_zero.mpr (Ne.symm hne)]; ring
    | inr i =>
      cases j with
      | inl j =>
        have hne : z i ≠ x j := fun e => Sum.inr_ne_inl (hinj (a₁ := .inr i) (a₂ := .inl j) e)
        have hz := Real.sq_sqrt (neg_nonneg.mpr (hm i))
        simp only [scaledWeights, dividedWeights, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
          Sum.elim_inl, Sum.elim_inr, sub_zero, div_pow, hz, tangentCoeff, resCoeff]
        field_simp [sub_ne_zero.mpr hne]; ring
      | inr j => simp only [scaledWeights, dividedWeights, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
          Sum.elim_inr]; field_simp
  · funext i; simp [scaledWeights, dividedWeights, hr]

private lemma tangent_dom_distinct {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype K]
    (h : FamilyComparison) (M : FiniteModel) (P : I ⊕ J → M.algebra.toStarSubalgebra)
    (hp : ∀ i, IsStarProjection (P i)) (x t a : I → ℝ) (z l m w c : J → ℝ) (s d : K → ℝ)
    (ht : ∀ i, 0 < t i) (hm : ∀ j, m j ≤ 0) (hw : ∀ j, 0 ≤ w j)
    (hinj : Function.Injective (Sum.elim x z)) (hs : ∀ k i, s k ≠ x i) :
    Dominated (fun i j => (M.trace (P i*P j)).re) (tangentWeights x t a z l m w c s d) := by
  let W := scaledWeights x t a z l m w c s d
  have hcont : Continuous W := by
    apply Continuous.prodMk
    · apply continuous_pi; intro i; apply continuous_pi; intro j
      cases i <;> cases j <;> dsimp [W, scaledWeights] <;> fun_prop
    · exact continuous_const
  have he : W 0 = tangentWeights x t a z l m w c s d := by
    refine Prod.ext ?_ rfl
    funext i j; cases i <;> cases j <;> simp [W, scaledWeights, tangentWeights]
  rw [← he]
  apply Dominated.limit (L := 𝓝[>] (0:ℝ)) (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with ρ hρ
  change 0 < ρ at hρ
  rw [show W ρ = _ from scaled_eq x t a z l m w c s d hm hinj hs hρ.ne']
  apply Dominated.smul _ (inv_nonneg.mpr hρ.le)
  apply h.nonnegative_weights M P hp _ _ _ _ _ hinj
  rintro (i|j)
  · exact (ht i).le
  · exact mul_nonneg hρ.le (hw j)

/-- Tangent score transfer at arbitrary (possibly repeated) base and test sites.
Only the actual resolvent denominators must be nonzero. -/
theorem FamilyComparison.tangent_dom {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype K]
    (h : FamilyComparison) (M : FiniteModel) (P : I ⊕ J → M.algebra.toStarSubalgebra)
    (hp : ∀ i, IsStarProjection (P i)) (x t a : I → ℝ) (z l m w c : J → ℝ) (s d : K → ℝ)
    (ht : ∀ i, 0 < t i) (hm : ∀ j, m j ≤ 0) (hw : ∀ j, 0 ≤ w j)
    (hz : ∀ j i, z j ≠ x i) (hs : ∀ k i, s k ≠ x i) :
    Dominated (fun i j => (M.trace (P i*P j)).re) (tangentWeights x t a z l m w c s d) := by
  classical
  obtain ⟨v, hv⟩ := eventually_injective_sites (Sum.elim x z)
  let X (e : ℝ) (i : I) := x i+e*v (.inl i)
  let Z (e : ℝ) (j : J) := z j+e*v (.inr j)
  have nz (k i) : ∀ᶠ e in 𝓝[>] (0:ℝ), s k ≠ X e i := by
    have ct : ContinuousAt (fun e : ℝ => X e i) 0 := by dsimp [X]; fun_prop
    have nev : X 0 i ≠ s k := by simpa [X] using (Ne.symm (hs k i))
    have hev := (ct.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).eventually (isOpen_ne.mem_nhds nev)
    exact hev.mono fun e he => Ne.symm he
  have H : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ k i, s k ≠ X e i := Filter.eventually_all.mpr fun k => Filter.eventually_all.mpr (nz k)
  let W (e : ℝ) := tangentWeights (X e) t a (Z e) l m w c s d
  have hz0 (j i) : Z 0 j-X 0 i ≠ 0 := by simpa [X,Z] using sub_ne_zero.mpr (hz j i)
  have hs0 (k i) : s k-X 0 i ≠ 0 := by simpa [X] using sub_ne_zero.mpr (hs k i)
  have hcont : ContinuousAt W 0 := by
    apply ContinuousAt.prodMk
    · apply continuousAt_pi.mpr; intro i; apply continuousAt_pi.mpr; intro j
      cases i with
      | inl i => cases j with
        | inl j => by_cases hi : i=j <;> simp only [hi, ↓reduceIte, oldPair, resCoeff] <;>
            fun_prop (disch := first | apply hs0 | simpa [X] using sub_ne_zero.mpr (hs _ _))
        | inr j => dsimp [W, tangentWeights, tangentCoeff, resCoeff]; fun_prop (disch := apply hz0)
      | inr hidx => cases j with
        | inl i => dsimp [W, tangentWeights, tangentCoeff, resCoeff]; fun_prop (disch := apply hz0)
        | inr j' => exact continuousAt_const
    · apply continuousAt_pi.mpr; rintro (i|j)
      · dsimp [W, tangentWeights, oldPair, resCoeff]; fun_prop (disch := apply hs0)
      · exact continuousAt_const
  have base : W 0 = tangentWeights x t a z l m w c s d := by simp [W,X,Z]
  rw [← base]
  apply Dominated.limit (L := 𝓝[>] (0:ℝ)) (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [hv,H] with e he hden
  apply tangent_dom_distinct h M P hp _ _ _ _ _ _ _ _ _ _ ht hm hw _ hden
  have eq : Sum.elim (X e) (Z e) = fun i => Sum.elim x z i+e*v i := by funext i; cases i <;> rfl
  rwa [eq]

end SynchronousBinary.Six
