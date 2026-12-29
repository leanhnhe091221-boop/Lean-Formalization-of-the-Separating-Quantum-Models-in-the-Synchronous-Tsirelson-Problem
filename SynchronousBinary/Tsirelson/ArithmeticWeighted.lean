import SynchronousBinary.Tsirelson.ArithmeticAnalytic
import SynchronousBinary.Tsirelson.ArithmeticRestriction
import Mathlib.FieldTheory.Separable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Homogeneous primitive elements. The roots on every line whose
direction avoids a discriminant are meromorphic at infinity. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Filter Topology Polynomial

variable {J : Type*}

def evalComplex (v : J → ℂ) : RationalParameters J →+* ℂ :=
  MvPolynomial.eval₂Hom (Rat.castHom ℂ) v

def evaluated (P : Polynomial (RationalParameters J)) (v : J → ℂ) :=
  P.map (evalComplex v)

theorem evalComplex_nat (b : Parameters J) :
    evalComplex (complexVector b) = (Rat.castHom ℂ).comp (evalAt b) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [evalComplex,evalAt]
  · intro j
    simp [evalComplex,evalAt,complexVector]

theorem evaluated_nat (P : Polynomial (RationalParameters J))
    (F : Parameters J → ℤ[X]) (he : ∀ b, (F b).map (algebraMap ℤ ℚ) = P.map (evalAt b))
    (b : Parameters J) : evaluated P (complexVector b) = (F b).map (Int.castRingHom ℂ) := by
  have h : (Rat.castHom ℂ).comp (algebraMap ℤ ℚ) = Int.castRingHom ℂ := by
    ext x
    simp
  rw [evaluated,evalComplex_nat,← Polynomial.map_map,← he,Polynomial.map_map,h]

theorem evalComplex_homogeneous {Q : RationalParameters J} {k : ℕ}
    (h : Q.IsHomogeneous k) (c : ℂ) (v : J → ℂ) :
    evalComplex (c • v) Q = c^k * evalComplex v Q := by
  change MvPolynomial.eval₂ _ _ Q = _ * MvPolynomial.eval₂ _ _ Q
  rw [MvPolynomial.eval₂_eq,MvPolynomial.eval₂_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  rw [← h.degree_eq_sum_deg_support hm,mul_left_comm]

theorem generic_simple (P : Polynomial (RationalParameters J)) (hp : P.Monic)
    (hi : Irreducible P) (hd : P.natDegree ≠ 0) :
    ∃ E : RationalParameters J, E ≠ 0 ∧
      ∀ b : Parameters J, evalAt b E ≠ 0 → (evaluated P (complexVector b)).Separable := by
  have hne : P.derivative ≠ 0 := derivative_ne_zero.mpr hd
  have hr : IsRelPrime P P.derivative :=
    hi.isRelPrime_iff_not_dvd.mpr fun h =>
      (degree_derivative_lt hp.ne_zero).not_ge (degree_le_of_dvd h hne)
  let E := P.resultant P.derivative * P.derivative.leadingCoeff
  refine ⟨E,mul_ne_zero (resultant_ne_zero_of_relprime hp.ne_zero hr)
    (leadingCoeff_ne_zero.mpr hne),?_⟩
  intro b hb
  let f := evalComplex (complexVector b)
  have hE : f E ≠ 0 := by
    unfold f
    rw [evalComplex_nat,RingHom.comp_apply]
    exact Rat.cast_ne_zero.mpr hb
  unfold E at hE
  rw [_root_.map_mul] at hE
  obtain ⟨hR,hL⟩ := mul_ne_zero_iff.mp hE
  have hs : (P.map f).resultant (P.derivative.map f) ≠ 0 := by
    rw [hp.natDegree_map,natDegree_map_of_leadingCoeff_ne_zero _ hL,resultant_map_map]
    exact hR
  change (P.map f).Separable
  rw [separable_def,derivative_map]
  by_contra h
  exact hs (resultant_eq_zero_iff.mpr ⟨.inl (hp.map f).ne_zero,h⟩)

private theorem enumerate_roots (P : ℂ[X]) (hp : P.Monic) (hs : P.Separable)
    (D : ℕ) (hd : P.natDegree = D) :
    ∃ r : Fin D → ℂ, Function.Injective r ∧ (∀ i, P.eval (r i) = 0) ∧
      (∀ i, P.derivative.eval (r i) ≠ 0) := by
  classical
  have hcard : Fintype.card ↥P.roots.toFinset = D := by
    rw [Fintype.card_coe,Multiset.toFinset_card_of_nodup (nodup_roots hs),
      ← (IsAlgClosed.splits P).natDegree_eq_card_roots,hd]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let r := fun i => (e i).val
  have hr (i : Fin D) : P.eval (r i) = 0 :=
    (mem_roots hp.ne_zero).mp (Multiset.mem_toFinset.mp (e i).property)
  refine ⟨r,Subtype.val_injective.comp e.injective,hr,?_⟩
  intro i
  simpa only [eval₂_id] using hs.eval₂_derivative_ne_zero (RingHom.id ℂ)
    (x := r i) (by rw [eval₂_id]; exact hr i)

variable [Fintype J]

private theorem residual_analytic (P : Polynomial (RationalParameters J)) (d : J → ℂ) (c : ℂ) :
    AnalyticAt ℂ (fun z : (J → ℂ) × ℂ => (evaluated P (d+z.1)).eval (c+z.2)) 0 := by
  have ha (Q : RationalParameters J) :
      AnalyticAt ℂ (fun z : (J → ℂ) × ℂ => evalComplex (d+z.1) Q) 0 := by
    induction Q using MvPolynomial.induction_on with
    | C r =>
      simp only [evalComplex,MvPolynomial.eval₂Hom_C]
      exact analyticAt_const
    | add p q hp hq =>
      simp only [_root_.map_add]
      exact hp.add hq
    | mul_X p j hp =>
      have h : ∀ v : J → ℂ, evalComplex v (MvPolynomial.X j) = v j := by
        intro v; simp [evalComplex]
      simp only [_root_.map_mul,h,Pi.add_apply]
      exact hp.mul (analyticAt_const.add (((ContinuousLinearMap.proj j :
        (J → ℂ) →L[ℂ] ℂ).analyticAt _).comp analyticAt_fst))
  rw [P.as_sum_range_C_mul_X_pow]
  simp only [evaluated,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow,map_C,map_X,
    eval_finsetSum,eval_mul,eval_pow,eval_C,eval_X]
  apply Finset.analyticAt_fun_sum
  exact fun j _ => (ha _).mul ((analyticAt_const.add analyticAt_snd).pow _)

/-- Coefficient homogeneity for a primitive variable of weight w. -/
def WeightLaw (P : Polynomial (RationalParameters J)) (D w : ℕ) : Prop :=
  ∀ j, (P.coeff j).IsHomogeneous (w * (D-j))

theorem regular_polar (P : Polynomial (RationalParameters J)) (hp : P.Monic)
    (D w : ℕ) (hd : P.natDegree = D) (hw : WeightLaw P D w)
    (F : Parameters J → ℤ[X]) (he : ∀ b, (F b).map (algebraMap ℤ ℚ) = P.map (evalAt b))
    (d : Parameters J) (hs : (evaluated P (complexVector d)).Separable) :
    ∃ z : Parameters J → ℕ → Fin D → ℂ,
      (∀ i, PolarSlices w (fun b n => z b n i)) ∧
      ∀ a, ∀ᶠ n in atTop, (F (affinePoint a d n)).map (Int.castRingHom ℂ) =
        rootBlock Finset.univ (z a n) := by
  let Q := fun y => evaluated P (complexVector d + y)
  have hQ (y : J → ℂ) : (Q y).Monic := hp.map _
  have hD (y : J → ℂ) : (Q y).natDegree = D := (hp.natDegree_map _).trans hd
  have hsep : (Q 0).Separable := by simpa [Q] using hs
  obtain ⟨r,hi,hr,hr'⟩ := enumerate_roots _ (hQ 0) hsep D (hD 0)
  obtain ⟨g,hg,hg'⟩ := complex_roots Q r (residual_analytic P (complexVector d)) hQ
    (fun y => by rw [Fintype.card_fin]; exact hD y) hi hr hr'
  let z (a : Parameters J) (n : ℕ) (i : Fin D) :=
    (n : ℂ)^w * g i ((n : ℂ)⁻¹ • complexVector a)
  refine ⟨z,fun i => ⟨g i,hg i,fun _ => Eventually.of_forall fun _ => rfl⟩,?_⟩
  intro a
  have ht : Tendsto (fun n : ℕ => (n : ℂ)⁻¹ • complexVector a) atTop (𝓝 0) := by
    simpa only [one_div,zero_smul] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℂ)).smul_const (complexVector a)
  filter_upwards [ht.eventually hg',eventually_gt_atTop 0] with n hn hn'
  let y := (n : ℂ)⁻¹ • complexVector a
  have hn'' : (n : ℂ) ≠ 0 := by exact_mod_cast hn'.ne'
  have hx : complexVector (affinePoint a d n) = (n : ℂ) • (complexVector d + y) := by
    ext i
    simp only [complexVector,affinePoint,y,Pi.smul_apply,Pi.add_apply,smul_eq_mul,
      Nat.cast_add,Nat.cast_mul]
    rw [mul_add,mul_inv_cancel_left₀ hn'',add_comm]
  ext j
  rw [← evaluated_nat _ _ he,hx,rootBlock.scale _ (fun i => g i y) ((n : ℂ)^w),
    ← hn,Finset.card_univ,Fintype.card_fin]
  simp only [Q,evaluated,coeff_map,evalComplex_homogeneous (hw j),pow_mul,y]

end SynchronousBinary.Tsirelson.Word
