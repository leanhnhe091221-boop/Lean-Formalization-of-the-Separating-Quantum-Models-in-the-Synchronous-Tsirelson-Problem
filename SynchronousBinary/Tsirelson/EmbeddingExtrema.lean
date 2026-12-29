import SynchronousBinary.Tsirelson.FactorImplications
import SynchronousBinary.Tsirelson.EmbeddingResponse

/-! Removing the factor restriction from a linear comparison under E₅.
A continuous linear score attains its minimum over all traces at
an extreme trace. The argument keeps the source projections
fixed while changing the trace. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Restricted
open Weighted.Horn TracialGNS Response
open scoped ComplexOrder
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem trace_into {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (ht : ∀ a b, τ (a*b) = τ (b*a)) (a b : A) :
    (τ (a*b)).re =
      (vonNeumannTrace τ ht (intoVonNeumann τ ht a * intoVonNeumann τ ht b)).re := by
  rw [← map_mul,vonNeumannTrace_into]

/-- Reducing a continuous linear functional of the trace to one finite
factor. The map allows arbitrary source identities to be transported. -/
theorem factor_minimum {ι : Type} {X : Moments ι} (r : NormalTracialRealization X)
    (L : (r.algebra.toStarSubalgebra → ℂ) →L[ℝ] ℝ) :
    ∃ (Z : Moments ι) (s : NormalTracialRealization Z)
      (π : r.algebra.toStarSubalgebra →⋆ₐ[ℂ] s.algebra.toStarSubalgebra),
      VonNeumannFactor.IsFactor s.algebra ∧ (∀ i, s.projections i = π (r.projections i)) ∧
      L (fun a => s.trace (π a)) ≤ L (fun a => r.trace a) := by
  let T := traces r.algebra.toStarSubalgebra
  have htT : IsCompact T := traces_compact
  have ht' : (fun a => r.trace a) ∈ T := trace_mem r.trace r.normalized r.cyclic
  have h : IsExposed ℝ T {f ∈ T | ∀ g ∈ T, (-L) g ≤ (-L) f} :=
    fun _ => ⟨-L,rfl⟩
  obtain ⟨z,hz,hmax⟩ := htT.exists_isMaxOn ⟨_,ht'⟩ (-L).continuous.continuousOn
  obtain ⟨f,hf'⟩ := (h.isCompact htT).extremePoints_nonempty ⟨z,hz,hmax⟩
  have hf := h.isExtreme.extremePoints_subset_extremePoints hf'
  have hle : L f ≤ L (fun a => r.trace a) := neg_le_neg_iff.mp (hf'.1.2 _ ht')
  obtain ⟨θ,rfl⟩ := positive_of_trace hf.1
  have hθ : θ 1 = 1 := hf.1.1
  have ht : ∀ a b, θ (a*b) = θ (b*a) := hf.1.2.2.2.1
  let π := intoVonNeumann θ ht
  let Z : Moments ι := fun i j => (θ (r.projections i * r.projections j)).re
  have hm (i j : ι) : Z i j =
      (vonNeumannTrace θ ht (π (r.projections i) * π (r.projections j))).re := by
    exact trace_into θ ht (r.projections i) (r.projections j)
  let s : NormalTracialRealization Z :=
    ⟨θ.GNS,vonNeumannAlgebra θ ht,vonNeumannTrace θ ht,(vonNeumannTrace_one θ ht).trans hθ,
     vonNeumannTrace_cyclic θ ht,vonNeumannTrace_faithful θ ht,
     vonNeumannTrace_normal_positive θ ht,vonNeumann_isometry_unitary θ ht,
     fun i => π (r.projections i),fun i => (r.isProjection i).map π,hm⟩
  refine ⟨Z,s,π,extreme_factor θ ht hθ hf,fun _ => rfl,?_⟩
  have eq : (fun a => s.trace (π a)) = (fun a => θ a) :=
    funext (vonNeumannTrace_into θ ht)
  rwa [eq]

theorem compare_in_factor {ι : Type} [Fintype ι]
    (F : Moments ι → ℝ) (hF : Continuous F)
    (hlin : ∀ (a b : ℝ) (x y : Moments ι), F (a • x + b • y) = a * F x + b * F y)
    (X : Moments ι) (r : NormalTracialRealization X)
    (S : Set (Moments ι))
    (step : ∀ (Z : Moments ι) (s : NormalTracialRealization Z),
      VonNeumannFactor.IsFactor s.algebra →
      ∀ π : r.algebra.toStarSubalgebra →⋆ₐ[ℂ] s.algebra.toStarSubalgebra,
      (∀ i, s.projections i = π (r.projections i)) →
      ∃ Y ∈ S, F Y ≤ F Z) : ∃ Y ∈ S, F Y ≤ F X := by
  let Q : (r.algebra.toStarSubalgebra → ℂ) → Moments ι :=
    fun f i j => (f (r.projections i * r.projections j)).re
  have lin (a b : ℝ) (f g : r.algebra.toStarSubalgebra → ℂ) :
      F (Q (a • f + b • g)) = a * F (Q f) + b * F (Q g) := by
    rw [← hlin]
    congr 1
    funext i j
    simp only [Q,Pi.add_apply,Pi.smul_apply,Complex.add_re,← Complex.coe_smul,
      smul_eq_mul,Complex.re_ofReal_mul]
  let L : (r.algebra.toStarSubalgebra → ℂ) →L[ℝ] ℝ :=
    { toFun := fun f => F (Q f)
      map_add' := fun f g => by simpa using lin 1 1 f g
      map_smul' := fun a f => by simpa using lin a 0 f f
      cont := hF.comp (show Continuous Q by unfold Q; fun_prop) }
  obtain ⟨Z,s,π,hf,hp,hle⟩ := factor_minimum r L
  obtain ⟨W,hw,he⟩ := step Z s hf
    π hp
  have hx : Q (fun a => r.trace a) = X := by
    funext i j
    exact (r.moments i j).symm
  have hz : Q (fun a => s.trace (π a)) = Z := by
    funext i j
    rw [s.moments,hp,hp,← map_mul]
  change F (Q (fun a => s.trace (π a))) ≤ F (Q (fun a => r.trace a)) at hle
  rw [hz,hx] at hle
  exact ⟨W,hw,he.trans hle⟩

theorem compare_under_E (h5 : E 5) {ι : Type} [Fintype ι]
    (F : Moments ι → ℝ) (hF : Continuous F)
    (hlin : ∀ (a b : ℝ) (x y : Moments ι), F (a • x + b • y) = a * F x + b * F y)
    (X : Moments ι) (r : NormalTracialRealization X)
    (S : Set (Moments ι))
    (step : ∀ (Z : Moments ι) (s : NormalTracialRealization Z),
      VonNeumannFactor.IsFactor s.algebra → AmplificationTest s.trace 5 →
      ∀ π : r.algebra.toStarSubalgebra →⋆ₐ[ℂ] s.algebra.toStarSubalgebra,
      (∀ i, s.projections i = π (r.projections i)) →
      ∃ Y ∈ S, F Y ≤ F Z) : ∃ Y ∈ S, F Y ≤ F X :=
  compare_in_factor F hF hlin X r S fun Z s hf => step Z s hf
    (h5.amplificationTest s.algebra s.trace s.normalized s.cyclic s.faithful s.normal)

theorem Transfers.general (h5 : E 5) {d : ℕ} {A : Data d} (h : Transfers A) :
    Response.Transfers A := by
  rintro l X ⟨r⟩
  let F : Moments (Fin d) → ℝ := fun M => lin l M - quad A M / 2
  have hc : Continuous F := by unfold F lin quad; fun_prop
  have hl (a b : ℝ) (x y : Moments (Fin d)) :
      F (a • x + b • y) = a * F x + b * F y := by
    simp only [F,lin,quad,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib]
    simp only [mul_left_comm (l _) a,mul_left_comm (l _) b,
      mul_left_comm (A _ _) a,mul_left_comm (A _ _) b,← Finset.mul_sum]
    ring
  exact compare_under_E h5 F hc hl X r {Y | MatrixApproximable Y}
    (fun Z s hf ha _ _ => h l Z ⟨s,hf,.inl ha⟩)

theorem FaceTransfers.of_ready
    (h5 : ∀ X : Space.{0}, Five.Normal X → VonNeumannFactor.IsFactor X.M → Five.Ready X)
     {d : ℕ} {A : Data d} (h : FaceTransfers A) :
    Response.FaceTransfers A := by
  rintro η l X ⟨r,hs⟩
  let F : Moments (Fin d) → ℝ := fun M => quad A M + lin l M
  have hc : Continuous F := by unfold F lin quad; fun_prop
  have hl (a b : ℝ) (x y : Moments (Fin d)) :
      F (a • x + b • y) = a * F x + b * F y := by
    simp only [F,lin,quad,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib]
    simp only [mul_left_comm (l _) a,mul_left_comm (l _) b,
      mul_left_comm (A _ _) a,mul_left_comm (A _ _) b,← Finset.mul_sum]
    ring
  let S := {Y : Data d | MatrixApproximable Y ∧ ScalarSum η Y}
  have step (Z : Data d) (s : NormalTracialRealization Z)
      (hf : VonNeumannFactor.IsFactor s.algebra) 
      (π : r.algebra.toStarSubalgebra →⋆ₐ[ℂ] s.algebra.toStarSubalgebra)
      (hp : ∀ i, s.projections i = π (r.projections i)) : ∃ Y ∈ S, F Y ≤ F Z := by
    have he : ∑ i, s.projections i = (η:ℂ) • 1 := by
      simp only [hp,← map_sum,hs,map_smul,map_one]
    obtain ⟨Y,hy,hy',hY⟩ := h η l Z ⟨s,he⟩ ⟨s,hf,h5 (Five.space s) ⟨s.faithful,s.normal⟩ hf⟩
    exact ⟨Y,⟨hy,hy'⟩,hY⟩
  obtain ⟨Y,⟨hy,hy'⟩,hY⟩ := compare_in_factor F hc hl X r S step
  exact ⟨Y,hy,hy',hY⟩

theorem FaceTransfers.general (h5 : E 5) {d : ℕ} {A : Data d} (h : FaceTransfers A) :
    Response.FaceTransfers A :=
  h.of_ready fun X hn _ =>
    .inl (h5.amplificationTest X.M X.tr X.one X.cyc hn.1 hn.2)

end SynchronousBinary.Tsirelson.Restricted
