import SynchronousBinary.Tsirelson.FlowSectionFrame
import SynchronousBinary.Tsirelson.FlowSectionODE
import SynchronousBinary.Tsirelson.ResponseMoment

/-! Evaluation in the regular Cayley chart and constancy of the transported
moment along the homotopy of Lemma 7.2. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Flow
open Filter Topology
local notation "I" => unitInterval
set_option maxHeartbeats 700000
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

private def ev (t : I) : C(I,A) →* A where
  toFun x := x t
  map_one' := rfl
  map_mul' _ _ := rfl

theorem regular_apply {x : C(I,A)} (h : Regular x) (t : I) : Regular (x t) :=
  ⟨h.1.map (ev t), h.2.map (ev t)⟩

theorem resolv_apply {x : C(I,A)} (h : Regular x) (t : I) :
    resolv x t = resolv (x t) := by
  apply (regular_apply h t).1.mul_left_cancel
  refine Eq.trans ?_ (Ring.mul_inverse_cancel _ (regular_apply h t).1).symm
  exact ContinuousMap.ext_iff.mp (Ring.mul_inverse_cancel _ h.1) t

theorem cay_apply {x : C(I,A)} (h : Regular x) (t : I) :
    cay x t = cay (x t) := by
  simp only [cay, ContinuousMap.sub_apply, ContinuousMap.add_apply,
    ContinuousMap.one_apply, resolv_apply h]

theorem rotate_apply {x : C(I,A)} (h : Regular x) (y : C(I,A)) (t : I) :
    rotate x y t = rotate (x t) (y t) := by
  simp only [rotate, ContinuousMap.mul_apply, cay_apply h, cay_apply h.neg,
    ContinuousMap.neg_apply]

theorem twirl_apply {x : C(I,A)} (h : Regular x) (y : C(I,A)) (t : I) :
    twirl x y t = twirl (x t) (y t) := by
  simp only [twirl, ContinuousMap.mul_apply, resolv_apply h, resolv_apply h.neg,
    ContinuousMap.neg_apply]

variable [StarRing A] [ContinuousStar A] (F : Frame A) {X : C(I,A)}

theorem good_apply (h : (frame F).Good X) (t : I) : F.Good (X t) :=
  fun i => regular_apply (h i) t

theorem block_apply (h : (frame F).Good X) (i : Fin 4) (t : I) :
    (frame F).block X i t = F.block (X t) i :=
  rotate_apply (h i) ((frame F).s i) t

theorem mu_apply (h : (frame F).Good X) (t : I) :
    (frame F).mu X t = F.mu (X t) := by
  simp only [Frame.mu, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    ContinuousMap.sub_apply, frame_w, frame_s, block_apply F h]

theorem R_apply (h : (frame F).Good X) (V : C(I,A)) (i : Fin 4) (t : I) :
    (frame F).R X V i t = F.R (X t) (V t) i :=
  twirl_apply (h i) ((frame F).T i V) t

theorem dmu_apply (h : (frame F).Good X) (V : C(I,A)) (t : I) :
    (frame F).dmu X V t = F.dmu (X t) (V t) := by
  simp only [Frame.dmu, bracket, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    ContinuousMap.sub_apply, ContinuousMap.mul_apply, frame_w, block_apply F h, R_apply F h]

theorem B_apply (h : (frame F).Good X) (t : I) :
    (frame F).B X t = F.B (X t) := by
  unfold Frame.B
  rw [ContinuousMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousMap.smul_apply, frame_U, ContinuousMap.sub_apply, twirl_apply (h i)]
  rfl

theorem adjoint_apply (h : (frame F).Good X) (Y : Fin 4 → C(I,A)) (t : I) :
    (frame F).adjoint X Y t = F.adjoint (X t) (fun i => Y i t) := by
  unfold Frame.adjoint
  rw [ContinuousMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousMap.smul_apply, frame_U, twirl_apply (h i)]
  simp only [bracket, ContinuousMap.sub_apply, ContinuousMap.mul_apply, rotate_apply (h i).neg]
  rfl

theorem C_apply (h : (frame F).Good X) (V : C(I,A)) (t : I) :
    (frame F).C X V t = F.C (X t) (V t) := by
  simp only [Frame.C, adjoint_apply F h, R_apply F h V]

theorem D_apply (h : (frame F).Good X) (G : C(I,A)) (t : I) :
    (frame F).D X G t = F.D (X t) (G t) :=
  adjoint_apply F h (fun _ => G) t

omit [NormedAlgebra ℝ A] [StarRing A] [ContinuousStar A] in
theorem bracket_apply (x y : C(I,A)) (t : I) :
    bracket x y t = bracket (x t) (y t) := rfl

theorem complete_equation {x v g : C(I,A)} (h : (frame F).Good x)
    (hx : (frame F).E x = 0) (hv : (frame F).E v = 0)
    (hg : g = (frame F).B x + σ A ((frame F).C x v + ((frame F).D x g + g)))
    (r : C(I,A)) (hr : r = x - (frame F).mu x - σ A ((frame F).dmu x v - v) -
      bracket g (x + σ A ((frame F).mu x - x)))
    (hp : v = r - (frame F).E r) :
    (frame F).mu x - x + (v + σ A ((frame F).dmu x v - v)) +
      bracket g (x + σ A ((frame F).mu x - x)) = 0 := by
  apply ContinuousMap.ext
  intro t
  have hg' := ContinuousMap.ext_iff.mp hg t
  have hr' := ContinuousMap.ext_iff.mp hr t
  simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.zero_apply,
    σ_apply, bracket_apply, mu_apply F h, dmu_apply F h v, B_apply F h, C_apply F h v,
    D_apply F h g] at hg' hr' ⊢
  exact F.complete_equation (good_apply F h t)
    (ContinuousMap.ext_iff.mp hx t) (ContinuousMap.ext_iff.mp hv t)
    hg' (r t) hr' (ContinuousMap.ext_iff.mp hp t)

variable [CompleteSpace A]

omit [ContinuousStar A] in
theorem deriv_homotopy {x : ℝ → A} {t : ℝ} {v : A} (hx : HasDerivAt x v t)
    (h : F.Good (x t)) :
    HasDerivAt (fun r => x r + r • (F.mu (x r) - x r))
      (F.mu (x t) - x t + (v + t • (F.dmu (x t) v - v))) t := by
  have hd := hx.fun_add ((hasDerivAt_id' t).fun_smul ((F.deriv_mu hx h).fun_sub hx))
  rw [one_smul, ← add_assoc, add_comm] at hd
  exact hd

variable [StarModule ℝ A]

/-- A moment evolving by the negative commutator is constant in the moving frame. -/
theorem transport (g G x : C(I,A))
    (hg : ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (extend g) (extend g t * extend G t) t)
    (hs : star G = -G)
    (hx : ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (extend x) (-bracket (extend G t) (extend x t)) t)
    (h0 : g 0 = 1) : g 1 * x 1 * star (g 1) = x 0 := by
  have hd : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      HasDerivAt (extend (g * x * star g)) 0 t := by
    intro t ht
    have ds : star (extend G t) = -extend G t :=
      ContinuousMap.ext_iff.mp hs (Set.projIcc 0 1 zero_le_one t)
    have e := ((hg t ht).fun_mul (hx t ht)).fun_mul (hg t ht).star
    rw [star_mul,ds] at e
    have alg (a b c : A) :
        (a * b * c + a * -bracket b c) * star a +
          a * c * (-b * star a) = 0 := by
      unfold bracket
      noncomm_ring
    rw [alg] at e
    exact e
  simpa [h0] using eq_of_deriv_zero (g * x * star g) hd

/-- Conservation of the exact moment after imposing the completed gauge equation. -/
theorem transport_moment (g G X V : C(I,A))
    (hg : ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (extend g) (extend g t * extend G t) t)
    (hs : star G = -G)
    (hx : ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (extend X) (extend V t) t)
    (h0 : g 0 = 1) (h : (frame F).Good X)
    (he : (frame F).mu X - X + (V + σ A ((frame F).dmu X V - V)) +
      bracket G (X + σ A ((frame F).mu X - X)) = 0) :
    g 1 * F.mu (X 1) * star (g 1) = X 0 := by
  let Y := X + σ A ((frame F).mu X - X)
  have hy (t : ℝ) (ht : t ∈ I) :
      extend Y t = extend X t + t • (F.mu (extend X t) - extend X t) := by
    simp only [Y, extend, ContinuousMap.add_apply, σ_apply, Set.projIcc_of_mem _ ht,
      ContinuousMap.sub_apply, mu_apply F h]
  have dy : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      HasDerivAt (extend Y) (-bracket (extend G t) (extend Y t)) t := by
    intro t ht
    have ht' := Set.Ioo_subset_Icc_self ht
    have good : F.Good (extend X t) := good_apply F h _
    have e : F.mu (extend X t) - extend X t +
        (extend V t + t • (F.dmu (extend X t) (extend V t) - extend V t)) =
        -bracket (extend G t) (extend Y t) := by
      apply eq_neg_of_add_eq_zero_left
      have E := ContinuousMap.ext_iff.mp he (⟨t,ht'⟩ : I)
      simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.zero_apply,
        σ_apply, mu_apply F h, dmu_apply F h V] at E
      simp only [extend, Set.projIcc_of_mem _ ht']
      exact E
    rw [← e]
    apply (deriv_homotopy F (hx t ht) good).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs'
    exact hy s (Set.Ioo_subset_Icc_self hs')
  simpa [Y,mu_apply F h] using transport g G Y hg hs dy h0

end SynchronousBinary.Tsirelson.Response.Flow
