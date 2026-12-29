import SynchronousBinary.Tsirelson.WordShiftLocal
import SynchronousBinary.Tsirelson.FlowSectionMovingChart
import SynchronousBinary.Tsirelson.FlowSectionMoving

/-! Proposition 9.1. Only scalar paths in the eight physical parameters
and the moving orthogonal basis are needed. The operator-algebraic
coordinates, uniform constants and two successive limits are derived. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Shift
open Physical Matrix ScalarTrace Filter
open scoped Matrix.Norms.L2Operator ComplexOrder CStarAlgebra Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 150000

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
  {w : Rigid.Weights n} {V : Rigid.Mat n} {hv : Vᵀ * V = 1}
  {a : Parameters} {o : Option I ≃ Rigid.Site n}
  {c g : I → ℝ} {κ H η r : ℝ} {S : Set I}

structure Motion (w : Rigid.Weights n) (V : Rigid.Mat n) (a : Parameters)
    (o : Option I ≃ Rigid.Site n) (c : I → ℝ) (S : Set I) (g : I → ℝ) where
  W : ℕ → Rigid.Weights n
  B : ℕ → Rigid.Mat n
  A : ℕ → Parameters
  t : ℕ → ℝ
  μ : ℕ → ℝ
  f : I → ℝ
  price : ℕ → I → ℝ
  orth : ∀ k, (B k)ᵀ * B k = 1
  pos : ∀ k, 0 < t k
  lim : Tendsto t atTop (𝓝 0)
  weights : Rigid.Converges W w
  basis : Tendsto B atTop (𝓝 V)
  start : a.w = realW w
  diag : ∀ k, DiagonalAt (W k) (B k) o (A k) (t k) (μ k) c (price k)
  a₂ : Tendsto (fun k => (A k).a₂) atTop (𝓝 a.a₂)
  a₁ : Tendsto (fun k => (A k).a₁) atTop (𝓝 a.a₁)
  u : Tendsto (fun k => (A k).u) atTop (𝓝 a.u)
  v : Tendsto (fun k => (A k).v) atTop (𝓝 a.v)
  z : Tendsto (fun k => (A k).z) atTop (𝓝 a.z)
  prices : ∀ i, Tendsto (fun k => price k i) atTop (𝓝 (f i))
  select : ∀ i ∈ S, f i = g i

namespace Motion
variable (m : Motion w V a o c S g)

omit [Fintype I] in
theorem convergence (hv : Vᵀ * V = 1) :
    Generators.Converges atTop (fun k => gens (m.W k) (m.B k) (m.orth k)) (gens w V hv) :=
  (Generator.generators_converge m.weights).rotate m.orth hv m.basis

omit [Fintype I] in
theorem parameter (i : Fin 4) : Tendsto (fun k => (m.A k).w i) atTop (𝓝 (a.w i)) := by
  simp only [fun k => (m.diag k).weights,m.start]
  exact (Generator.generators_converge m.weights).weights i

def kernel (k : ℕ) := coefficients (m.W k) (m.B k) (m.orth k) o (m.A k)

omit [Fintype I] in
theorem kernel_limit (hv : Vᵀ * V = 1) (i j k l) :
    Tendsto (fun b => m.kernel b i j k l) atTop (𝓝 (coefficients w V hv o a i j k l)) := by
  have h := (m.convergence hv).dK m.parameter m.a₂ m.a₁ m.u m.v m.z
    (tendsto_const_nhds (x:=Matrix.single (o k) (o l) 1))
  exact ((Complex.continuous_re.tendsto _).comp
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h (o j)) (o i))).const_mul 2

omit [Fintype I] in
theorem parameters_bound : ∃ J : ℝ, ∀ᶠ k in atTop, (m.A k).Bounded J := by
  let total (x : Parameters) := (∑ i, |x.w i|) + |x.a₂| + |x.a₁| + |x.u| + |x.v| + |x.z|
  have h : Tendsto (fun k => total (m.A k)) atTop (𝓝 (total a)) :=
    (((((tendsto_finsetSum _ fun i _ => (m.parameter i).abs).add m.a₂.abs).add
      m.a₁.abs).add m.u.abs).add m.v.abs).add m.z.abs

  refine ⟨total a + 1,?_⟩
  filter_upwards [h.eventually (gt_mem_nhds (lt_add_one (total a)))] with k hk
  have hsum : 0 ≤ ∑ i, |(m.A k).w i| := by positivity
  have h' (i) : |(m.A k).w i| ≤ ∑ j, |(m.A k).w j| :=
    Finset.single_le_sum (f:=fun j => |(m.A k).w j|) (fun j _ => abs_nonneg _) (Finset.mem_univ _)
  have h₂ := abs_nonneg (m.A k).a₂
  have h₁ := abs_nonneg (m.A k).a₁
  have hu := abs_nonneg (m.A k).u
  have hv := abs_nonneg (m.A k).v
  have hz := abs_nonneg (m.A k).z
  unfold total at hk
  refine ⟨fun i => (h' i).trans ?_,?_,?_,?_,?_,?_⟩ <;> linarith

lemma widen {p : Parameters} {x y : ℝ} (hp : p.Bounded x) (h : x ≤ y) : p.Bounded y :=
  ⟨fun i => (hp.w i).trans h,hp.a₂.trans h,hp.a₁.trans h,hp.u.trans h,hp.v.trans h,hp.z.trans h⟩

theorem affine_data (hw : Rigid.Admissible w) (hv : Vᵀ * V = 1)
    (hk : 0 ≤ κ) (hu : κ ≤ 1) (N : Model) (hn : FaceModel N)
    (P : Matrix (Option I) (Option I) N.A) (hp : Solution N κ P) :
    ∃ M : ℝ, ∀ᶠ k in atTop, LocalData N P c κ (m.t k) (m.μ k)
      (allowance I M (m.t k)) (m.kernel k) (m.price k) := by
  obtain ⟨H,ε,K,hH,hε,hK,chart⟩ := (m.convergence hv).chart_bounds
  obtain ⟨δ,hd,stable⟩ := Rigid.moving_stability.{0} (Rigid.exact_of_admissible w hw)
    m.weights ε hε
  obtain ⟨J,hJ⟩ := m.parameters_bound
  let M := max (4*H) (max K J)
  have lim : Tendsto (fun k => 2*m.t k) atTop (𝓝 0) := by
    simpa only [mul_zero] using m.lim.const_mul 2
  refine ⟨M,?_⟩
  filter_upwards [chart,stable,hJ,lim.eventually (gt_mem_nhds hd),
    lim.eventually (gt_mem_nhds hε),m.lim.eventually (gt_mem_nhds zero_lt_one)]
    with k ch hs hj hδ he ht

  have km : K ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have jm : J ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have b : BoundedAt (m.W k) (m.B k) (m.orth k) (m.A k) M :=
    ⟨hK.trans km,widen hj jm,fun i => (ch.1 i).trans km⟩
  exact (m.diag k).local_data_affine b hk hu (m.pos k) ht.le he hH.le (le_max_left _ _)
    hδ hs ch.2 N hn P hp

theorem data (hw : Rigid.Admissible w) (hv : Vᵀ * V = 1)
    (hk : 0 ≤ κ) (hu : κ ≤ 1) (N : Model) (hn : Tested 5 N)
    (P : Matrix (Option I) (Option I) N.A) (hp : Solution N κ P) :
    ∃ M : ℝ, ∀ᶠ k in atTop, LocalData N P c κ (m.t k) (m.μ k)
      (allowance I M (m.t k)) (m.kernel k) (m.price k) :=
  m.affine_data hw hv hk hu N (.inl hn) P hp

end Motion

theorem deformation_of_motion (hw : Rigid.Admissible w) (hv : Vᵀ * V = 1)
    (hk : 0 ≤ κ) (hu : κ ≤ 1) (path : ∀ g, Nonempty (Motion w V a o c S g)) :
    Deformation c κ (coefficients w V hv o a) S := by
  intro N hn P hp g
  obtain ⟨m⟩ := path g
  obtain ⟨M,hM⟩ := m.affine_data hw hv hk hu N hn P hp
  obtain ⟨k,hk⟩ := eventually_atTop.1 hM
  let φ := fun j => k+j
  have hφ : Tendsto φ atTop atTop := tendsto_atTop_mono (fun j => Nat.le_add_left j k) tendsto_id
  refine ⟨m.f,m.t ∘ φ,m.μ ∘ φ,fun j => allowance I M (m.t (φ j)),m.kernel ∘ φ,
    m.price ∘ φ,m.select,m.lim.comp hφ,fun j => m.pos _,?_,?_,?_,fun j =>
      hk _ (Nat.le_add_right k j)⟩

  · intro i j l s
    exact (m.kernel_limit hv i j l s).comp hφ
  · intro i
    exact (m.prices i).comp hφ
  · simpa only [mul_zero,allowance,Function.comp_apply] using (m.lim.comp hφ).const_mul (dimension I ^ 2 * fieldCost M)

end SynchronousBinary.Tsirelson.Word.Shift
