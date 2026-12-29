import SynchronousBinary.Tsirelson.ArithmeticMultivariate
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Laurent constant terms along parallel lines. A Taylor coefficient
of order d is a homogeneous polynomial in the direction. Multiplication
by the d-th power of the line parameter makes this the constant term. -/

set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Filter Topology Polynomial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem pole_remainder {g : E → ℂ} {p : FormalMultilinearSeries ℂ E ℂ}
    (hg : HasFPowerSeriesAt g p 0) (d : ℕ) (v : E) :
    Tendsto (fun n : ℕ => (n : ℂ)^d *
      (g ((n : ℂ)⁻¹ • v) - p.partialSum (d+1) ((n : ℂ)⁻¹ • v))) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n : ℂ)⁻¹ • v) atTop (𝓝 (0 : E)) := by
    simpa only [one_div,zero_smul] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℂ)).smul_const v
  have ho := (hg.isBigO_sub_partialSum_pow (d+1)).comp_tendsto ht
  simp only [Function.comp_def,zero_add] at ho
  apply (((Asymptotics.isBigO_refl (fun n : ℕ => (n : ℂ)^d) atTop).norm_right).mul
    ho).trans_tendsto
  have ht' := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (‖v‖^(d+1))
  rw [zero_mul] at ht'
  apply ht'.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [norm_smul,norm_inv,norm_pow,Complex.norm_natCast,mul_pow,pow_succ,inv_pow]
  field_simp

private def polarPolynomial (p : FormalMultilinearSeries ℂ E ℂ) (d : ℕ) (v : E) : ℂ[X] :=
  ∑ j ∈ Finset.range (d+1), C (p j (fun _ => v)) * X^(d-j)

private theorem polar_eval (p : FormalMultilinearSeries ℂ E ℂ) (d : ℕ) (v : E)
    {n : ℕ} (hn : 0 < n) :
    (polarPolynomial p d v).eval (n : ℂ) =
      (n : ℂ)^d * p.partialSum (d+1) ((n : ℂ)⁻¹ • v) := by
  rw [polarPolynomial,eval_finsetSum,FormalMultilinearSeries.partialSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hj' : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [eval_mul,eval_C,eval_pow,eval_X,(p j).map_smul_univ (fun _ => (n : ℂ)⁻¹)
    (fun _ => v), Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    inv_pow,pow_sub₀ _ hn' hj']
  field_simp

private theorem polar_zero (p : FormalMultilinearSeries ℂ E ℂ) (d : ℕ) (v : E) :
    (polarPolynomial p d v).eval 0 = p d (fun _ => v) := by
  rw [polarPolynomial,eval_finsetSum,Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr
    (Nat.lt_succ_self _))]
  · simp
  intro j hj hj'
  have ht : d-j ≠ 0 := by have := Finset.mem_range.mp hj; omega
  simp [ht]

private theorem vanishing_polynomial {p : ℂ[X]}
    (ht : Tendsto (fun n : ℕ => p.eval (n : ℂ)) atTop (𝓝 0)) : p = 0 := by
  by_cases h : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero h] at ht ⊢
    simp only [eval_C] at ht
    rw [tendsto_nhds_unique tendsto_const_nhds ht,map_zero]
  have hh := p.tendsto_norm_atTop (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h))
    (z := fun n : ℕ => (n : ℂ)) (by simpa using (tendsto_natCast_atTop_atTop (R := ℝ)))
  exact (not_tendsto_nhds_of_tendsto_atTop hh _ ht.norm).elim

/-- If an evaluated germ is polynomial in the integer parameter, then
its specialized value at the base is a diagonal Taylor coefficient. -/
theorem atBase_pole {g : E → ℂ} {p : FormalMultilinearSeries ℂ E ℂ}
    (hg : HasFPowerSeriesAt g p 0) (d : ℕ) (v : E)
    {F : ℕ → ℂ} (he : ∀ᶠ n : ℕ in atTop, F n = (n : ℂ)^d * g ((n : ℂ)⁻¹ • v))
    {x : ℚ} (hx : AtBase F x) : p d (fun _ => v) = (x : ℂ) := by
  obtain ⟨q,hq,hf⟩ := hx
  let Q := q.map (Rat.castHom ℂ)
  have hev (n : ℕ) : Q.eval (n : ℂ) = ((q.eval (n : ℚ) : ℚ) : ℂ) := by
    rw [show (n : ℂ) = Rat.castHom ℂ (n : ℚ) by simp]
    rw [show Q = q.map (Rat.castHom ℂ) from rfl,eval_map,eval₂_at_apply]
    rfl
  have ht : Tendsto (fun n : ℕ => (Q - polarPolynomial p d v).eval (n : ℂ)) atTop (𝓝 0) := by
    apply (pole_remainder hg d v).congr'
    filter_upwards [he,hf,eventually_gt_atTop 0] with n hn hn' hn''
    rw [eval_sub,polar_eval _ _ _ hn'',hev,← hn',hn,mul_sub]
  have hz := sub_eq_zero.mp (vanishing_polynomial ht)
  rw [← polar_zero,← hz,← hq]
  simpa using hev 0

variable {J : Type*} [Fintype J]

def complexVector (b : Parameters J) : J → ℂ := fun i => b i

/-- A rational-linear projection fixing all rational values turns a
diagonal Taylor coefficient on the integer lattice into a polynomial over ℚ. -/
theorem projected_diagonal {d : ℕ} (p : ContinuousMultilinearMap ℂ (fun _ : Fin d => J → ℂ) ℂ) :
    ∃ q : RationalParameters J, ∀ (b : Parameters J) (x : ℚ),
      p (fun _ => complexVector b) = x → evalAt b q = x := by
  classical
  let ρ := (Algebra.linearMap ℚ ℂ).leftInverse
  have hρ (x : ℚ) : ρ (x : ℂ) = x :=
    LinearMap.leftInverse_apply_of_inj (f := Algebra.linearMap ℚ ℂ)
      (LinearMap.ker_eq_bot.mpr (show Function.Injective (Algebra.linearMap ℚ ℂ) from
        Rat.cast_injective)) x
  let e := Pi.basisFun ℂ J
  let Q (r : Fin d → J) : RationalParameters J :=
    (∏ i, MvPolynomial.X (r i)) * MvPolynomial.C (ρ (p (fun i => e (r i))))
  refine ⟨∑ r, Q r,?_⟩
  intro b x hx
  have he : complexVector b = ∑ j, (b j : ℂ) • e j := by
    simpa only [e,Pi.basisFun_repr,complexVector] using (e.sum_repr (complexVector b)).symm
  rw [← hρ x,← hx,he]
  rw [p.map_sum (α := fun _ => J) (fun _ j => (b j : ℂ) • e j)]
  rw [_root_.map_sum,_root_.map_sum]
  apply Finset.sum_congr rfl
  intro r _
  unfold Q evalAt
  rw [_root_.map_mul,_root_.map_prod,MvPolynomial.eval_C,
    p.map_smul_univ (fun i => (b (r i) : ℂ)) (fun i => e (r i))]
  simp only [MvPolynomial.eval_X]
  have hm := ρ.map_smul (∏ i, (b (r i) : ℚ)) (p (fun i => e (r i)))
  simpa only [Rat.smul_def, Rat.cast_prod,Rat.cast_natCast,Rat.cast_id,smul_eq_mul] using hm.symm

/-- A family of parallel slices in an analytic neighborhood of infinity. -/
def PolarSlices (D : ℕ) (F : Parameters J → ℕ → ℂ) : Prop :=
  ∃ g : (J → ℂ) → ℂ, AnalyticAt ℂ g 0 ∧ ∀ b : Parameters J, ∀ᶠ n : ℕ in atTop,
    F b n = (n : ℂ)^D * g ((n : ℂ)⁻¹ • complexVector b)

theorem PolarSlices.constant {D : ℕ} {F : Parameters J → ℕ → ℂ} (h : PolarSlices D F) :
    ∃ q : RationalParameters J, ∀ b : Parameters J, ∀ x : ℚ,
      AtBase (F b) x → evalAt b q = x := by
  obtain ⟨g,⟨p,hp⟩,he⟩ := h
  obtain ⟨q,hq⟩ := projected_diagonal (p D)
  exact ⟨q,fun b x hx => hq b x (atBase_pole hp D _ (he b) hx)⟩

theorem PolarSlices.meromorphic {D : ℕ} {F : Parameters J → ℕ → ℂ} (h : PolarSlices D F)
    (b : Parameters J) : MeromorphicInfinity (F b) := by
  obtain ⟨g,hg,he⟩ := h
  have hv : AnalyticAt ℂ (fun z : ℂ => z • complexVector b) 0 :=
    analyticAt_id.smul analyticAt_const
  have ht : AnalyticAt ℂ (fun z : ℂ => g (z • complexVector b)) 0 :=
    (show AnalyticAt ℂ g ((0 : ℂ) • complexVector b) by simpa using hg).comp (f := fun z : ℂ => z • complexVector b) hv
  refine ⟨fun z : ℂ => z⁻¹^D * g (z • complexVector b),?_,?_⟩
  · exact ((analyticAt_id.meromorphicAt.inv).pow _).mul ht.meromorphicAt
  filter_upwards [he b] with n hn
  rw [hn,inv_inv]

end SynchronousBinary.Tsirelson.Word
