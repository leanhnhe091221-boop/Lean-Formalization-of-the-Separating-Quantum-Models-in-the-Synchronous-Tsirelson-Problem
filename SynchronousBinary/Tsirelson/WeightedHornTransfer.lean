import SynchronousBinary.Tsirelson.WeightedHornHull
import SynchronousBinary.Tsirelson.WeightedHornFactor

/-! The factor reduction for the two-variable Horn problem. We use
Krein–Milman on all tracial states and take the GNS extension of each
extreme state. This avoids assuming an embedding in a bigger factor. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted
open MatrixAnalysis Filter VonNeumannProjection VonNeumannFactor TracialGNS Set
open scoped Topology Matrix.Norms.L2Operator ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

namespace Horn
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

def Fits (τ : A →ₚ[ℂ] ℂ) (X Y : A) : Prop :=
  ∃ q r s : ℝ → ℝ, increasingLaw τ X q ∧ increasingLaw τ Y r ∧
    increasingLaw τ (X+Y) s ∧ EqualBins q r s

omit [StarOrderedRing A] in
theorem data_mem_of_fits (τ : A →ₚ[ℂ] ℂ) {X Y : A} (h : Fits τ X Y)
    {K : ℝ} (hx : ‖X‖ ≤ K) (hy : ‖Y‖ ≤ K) :
    data τ X Y ∈ closure (trials K) := by
  obtain ⟨q,r,s,hq,hr,hs,h⟩ := h
  choose U V hu hv hw using fun m : ℕ => h (m+1) (Nat.succ_pos m)
  refine mem_closure_of_tendsto (b := atTop)
    (f := fun m => data normalizedTrace (U m) (V m)) ?_ (.of_forall fun m => ?_)
  · refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun k => ?_
    have lim {f : ℝ → ℝ} {Z : A} (hf : increasingLaw τ Z f)
        (W : (m : ℕ) → CMatrix (m+1)) (hW : ∀ m, Listed (W m) f) :
        Tendsto (fun m => (normalizedTrace ((W m)^k)).re) atTop (𝓝 (τ (Z^k)).re) := by
      rw [← hf.2.2 k]
      exact (tendsto_averages hf.1 hf.2.1 k).congr (fun m => ((hW m).trace k).symm)
    fin_cases i
    · exact lim hq U hu
    · exact lim hr V hv
    · exact lim hs (fun m => U m + V m) hw
  · exact ⟨m+1,Nat.succ_pos _,U m,V m,(hu m).choose,(hv m).choose,
      ((hu m).bound (Nat.succ_pos m) hq.1 hq.2.1).trans hx,
      ((hv m).bound (Nat.succ_pos m) hr.1 hr.2.1).trans hy,rfl⟩

/-- Approximation of pairs in a factor by bounded Hermitian matrices,
stated independently of the equal-bin criterion. -/
def FactorApproximation : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ),
    IsFactor N → τ 1 = 1 → (∀ x y, τ (x*y) = τ (y*x)) → (∀ x, τ (star x*x) = 0 → x = 0) →
    NormalOnPositive N τ → (∀ V, star V * V = (1 : N.toStarSubalgebra) → V * star V = 1) →
    ∀ {X Y : N.toStarSubalgebra}, IsSelfAdjoint X → IsSelfAdjoint Y →
      ∀ K, ‖X‖ ≤ K → ‖Y‖ ≤ K → data τ X Y ∈ closure (trials K)

theorem data_mem (h : FactorApproximation) (τ : A →ₚ[ℂ] ℂ)
    (hτ : τ 1 = 1) (ht : ∀ a b, τ (a*b) = τ (b*a))
    {X Y : A} (hx : IsSelfAdjoint X) (hy : IsSelfAdjoint Y)
    {K : ℝ} (hX : ‖X‖ ≤ K) (hY : ‖Y‖ ≤ K) :
    data τ X Y ∈ closure (trials K) := by
  let S := {f : A → ℂ | data f X Y ∈ closure (trials K)}
  have hc : IsClosed S := isClosed_closure.preimage
    (show Continuous (fun f : A → ℂ => data f X Y) by unfold data; fun_prop)
  have hv : Convex ℝ S := by
    intro f hf g hg a b ha hb hab
    have eq : data (a • f + b • g) X Y = a • data f X Y + b • data g X Y := by
      funext i k
      simp only [data,Pi.add_apply,Pi.smul_apply,Complex.add_re,← Complex.coe_smul,smul_eq_mul,Complex.re_ofReal_mul]
    change data (a • f + b • g) X Y ∈ closure (trials K)
    rw [eq]
    exact trials_convex K hf hg ha hb hab
  refine traces_induction hc hv ?_ (trace_mem τ hτ ht)
  intro f hf
  obtain ⟨θ,rfl⟩ := positive_of_trace hf.1
  have hθ : θ 1 = 1 := hf.1.1
  have ht' : ∀ a b, θ (a*b) = θ (b*a) := hf.1.2.2.2.1
  let N := vonNeumannAlgebra θ ht'
  let ν := vonNeumannTrace θ ht'
  let π := intoVonNeumann θ ht'
  have he : data θ X Y = data ν (π X) (π Y) := by
    funext i k
    have eq : ![π X,π Y,π X + π Y] i = π (![X,Y,X+Y] i) := by
      fin_cases i
      · rfl
      · rfl
      · exact (map_add π X Y).symm
    unfold data
    rw [eq,← map_pow π,vonNeumannTrace_into]
  change data θ X Y ∈ closure (trials K)
  rw [he]
  exact h N ν (extreme_factor θ ht' hθ hf) ((vonNeumannTrace_one θ ht').trans hθ)
    (vonNeumannTrace_cyclic θ ht') (vonNeumannTrace_faithful θ ht')
    (vonNeumannTrace_normal_positive θ ht') (vonNeumann_isometry_unitary θ ht')
    (hx.map π) (hy.map π) K ((NonUnitalStarAlgHom.norm_apply_le π _).trans hX)
    ((NonUnitalStarAlgHom.norm_apply_le π _).trans hY)

end Horn
open Horn

/-- The equal-bin theorem is needed only in finite factors. -/
def FiniteFactorHorn : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ),
    IsFactor N → τ 1 = 1 → (∀ x y, τ (x*y) = τ (y*x)) → (∀ x, τ (star x*x) = 0 → x = 0) →
    NormalOnPositive N τ → (∀ V, star V * V = (1 : N.toStarSubalgebra) → V * star V = 1) →
    ∀ {X Y : N.toStarSubalgebra}, IsSelfAdjoint X → IsSelfAdjoint Y → Fits τ X Y

theorem horn_pair_of_factor_approximation (h : FactorApproximation) : HornPair := by
  intro H _ _ _ N τ hτ ht _ _ _ x y
  have hm := data_mem h τ hτ ht x.X_sa y.X_sa (le_max_left ‖x.X‖ ‖y.X‖) (le_max_right _ _)
  obtain ⟨d,hd,U,V,hU,hV,he⟩ := from_hull ((norm_nonneg _).trans (le_max_left _ _)) hm
  exact ⟨d,hd,U,V,hU,hV,fun k => congrFun (congrFun he 0) k,fun k => congrFun (congrFun he 1) k,
    fun k => congrFun (congrFun he 2) k⟩

theorem horn_pair_of_finite_factor_horn (h : FiniteFactorHorn) : HornPair := by
  apply horn_pair_of_factor_approximation
  intro H _ _ _ N τ hf hτ ht hfaith hn hfin X Y hx hy K hX hY
  exact data_mem_of_fits τ (h N τ hf hτ ht hfaith hn hfin hx hy) hX hY

theorem triangle_of_finite_factor_horn (h : FiniteFactorHorn) :
    CycleTransfer (fun _ : Fin 3 => 1) :=
  triangle_of_horn (horn_pair_of_finite_factor_horn h)

end SynchronousBinary.Tsirelson.Weighted
