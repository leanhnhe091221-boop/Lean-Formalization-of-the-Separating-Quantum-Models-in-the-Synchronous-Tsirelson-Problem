import SynchronousBinary.Tsirelson.RestrictedProduct
import SynchronousBinary.FilterDiagonal
import SynchronousBinary.TraceClampEstimate
import SynchronousBinary.VonNeumannPositivePartTrace
import Mathlib.Analysis.SpecificLimits.Basic

/-! Surjectivity onto the concrete ultraproduct. We first approximate a
bounded self-adjoint element in the tracial Hilbert space, clip the
approximants by functional calculus, and take a diagonal section. Projections
lift by taking the support of a positive part in each coordinate. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Restricted
open Filter TracialGNS MatrixAnalysis VonNeumannOrder TracialPositivePart
open scoped ComplexOrder CStarAlgebra Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

namespace Space
variable (Y : Space)

/-- The canonical image in the Hilbert space of the trace. -/
def vec : Y.Alg →ₗ[ℂ] Y.tr.GNS :=
  (UniformSpace.Completion.toComplₗᵢ : Y.tr.PreGNS →ₗᵢ[ℂ] Y.tr.GNS).toLinearMap.comp
    Y.tr.toPreGNS.toLinearMap

theorem vec_inner (a b : Y.Alg) : Inner.inner ℂ (Y.vec a) (Y.vec b) = Y.tr (star a * b) :=
  UniformSpace.Completion.inner_coe (𝕜 := ℂ) (Y.tr.toPreGNS a) (Y.tr.toPreGNS b)

theorem vec_norm (a : Y.Alg) : ‖Y.vec a‖ = ‖Y.tr.toPreGNS a‖ :=
  UniformSpace.Completion.norm_coe _

theorem vec_inj (hf : ∀ x, Y.tr (star x*x) = 0 → x = 0) : Function.Injective Y.vec := by
  intro a b h
  apply sub_eq_zero.mp
  apply hf
  rw [← Y.vec_inner, map_sub, h, sub_self, inner_zero_left]

theorem realPart_dist_le (s t : Y.Alg) (ht : IsSelfAdjoint t) :
    dist (Y.vec (realPart s)) (Y.vec t) ≤ dist (Y.vec s) (Y.vec t) := by
  have h (x : Y.Alg) : ‖Y.vec (realPart x)‖ ≤ ‖Y.vec x‖ := by
    rw [realPart_apply_coe, LinearMap.map_smul_of_tower, map_add, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ)⁻¹)]
    have hh := norm_add_le (Y.vec x) (Y.vec (star x))
    have hs : ‖Y.vec (star x)‖ = ‖Y.vec x‖ := by
      rw [vec_norm,vec_norm,preGNS_norm_star Y.tr Y.cyc]
    rw [hs] at hh
    linarith
  have hp : (realPart (s - t) : Y.Alg) = (realPart s : Y.Alg) - t := by
    rw [map_sub]
    change (realPart s : Y.Alg) - (realPart t : Y.Alg) = _
    rw [ht.coe_realPart]
  have hh := h (s - t)
  rw [hp,map_sub,map_sub] at hh
  simpa only [dist_eq_norm] using hh

theorem clamp_dist_le (s t : Y.Alg) (hs : IsSelfAdjoint s) (ht : IsSelfAdjoint t) :
    dist (Y.vec (cstarNormClamp ‖t‖ s)) (Y.vec t) ≤ dist (Y.vec s) (Y.vec t) := by
  let R := Complex.reCLM.toLinearMap.comp (Y.tr.toLinearMap.restrictScalars ℝ)
  have hsq (z : Y.Alg) (hz : IsSelfAdjoint z) : R (z*z) = ‖Y.vec z‖^2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),vec_inner,hz.star_eq]
    rfl
  have h := trace_clamp_sq_sub_le R (fun a ha => (Y.tr.map_nonneg ha).1)
    (fun a b => congrArg Complex.re (Y.cyc a b)) ‖t‖ (norm_nonneg _) s t hs ht le_rfl
  rw [hsq _ ((cstarNormClamp_selfAdjoint _ _).sub ht),hsq _ (hs.sub ht),map_sub,map_sub] at h
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  simpa only [dist_eq_norm] using h

end Space

variable (X : ℕ → Space) (U : Ultrafilter ℕ)


theorem dist_tendsto (a b : Sections X) :
    Tendsto (fun n => ‖(X n).tr.toPreGNS (a n - b n)‖) (U : Filter ℕ)
      (𝓝 (dist ((product X U).vec (mk X U a)) ((product X U).vec (mk X U b)))) := by
  rw [dist_eq_norm, ← map_sub, ← map_sub, Space.vec_norm]
  exact norm_tendsto X U (a-b)

private def orbit : (product X U).Alg →ₗ[ℂ] (state X U).GNS :=
  (ContinuousLinearMap.apply ℂ (state X U).GNS (vacuum (state X U))).toLinearMap.comp
    (product X U).M.toStarSubalgebra.subtype.toLinearMap

private theorem orbit_norm (a : (product X U).Alg) : ‖orbit X U a‖ = ‖(product X U).vec a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ) ((product X U).vec a), Space.vec_inner]
  exact congrArg Complex.re
    (VonNeumannProjection.vectorTrace_star_mul (product X U).M (vacuum (state X U)) a).symm

theorem exists_approx (t : (product X U).Alg) (ε : ℝ) (hε : 0 < ε) :
    ∃ a : Sections X, dist ((product X U).vec (mk X U a)) ((product X U).vec t) < ε := by
  have hd : DenseRange (fun a => orbit X U (mk X U a)) := by
    apply UniformSpace.Completion.denseRange_coe.mono
    rintro y ⟨b,rfl⟩
    refine ⟨(state X U).ofPreGNS b, ?_⟩
    change (state X U).gnsStarAlgHom _ (vacuum (state X U)) = _
    rw [left_vacuum, PositiveLinearMap.toPreGNS_ofPreGNS]
  obtain ⟨a,ha⟩ := hd.exists_dist_lt (orbit X U t) hε
  rw [dist_comm, dist_eq_norm, ← map_sub, orbit_norm, map_sub] at ha
  exact ⟨a, by rwa [dist_eq_norm]⟩

theorem exists_bounded_approx (t : (product X U).Alg) (ht : IsSelfAdjoint t) (ε : ℝ) (hε : 0 < ε) :
    ∃ a : Sections X, ‖a‖ ≤ ‖t‖ ∧ dist ((product X U).vec (mk X U a)) ((product X U).vec t) < ε := by
  obtain ⟨a,ha⟩ := exists_approx X U t ε hε
  refine ⟨cstarNormClamp ‖t‖ (realPart a : Sections X),cstarNormClamp_norm_le _ (norm_nonneg _) _,?_⟩
  rw [map_cstarNormClamp _ _ _ (realPart a).property,map_realPart]
  exact lt_of_le_of_lt ((product X U).clamp_dist_le _ _ (realPart _).property ht)
    (lt_of_le_of_lt ((product X U).realPart_dist_le _ _ ht) ha)

theorem exists_diagonal (hU : (U : Filter ℕ) ≤ atTop) (K : ℝ)
    (a : ℕ → Sections X) (hA : ∀ k n, ‖a k n‖ ≤ K)
    (x : (product X U).tr.GNS)
    (hx : ∀ k, dist ((product X U).vec (mk X U (a k))) x ≤ 1 / ((k : ℝ) + 1)) :
    ∃ b : Sections X, (product X U).vec (mk X U b) = x := by
  classical
  let r : Nat → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hr : ∀ k, 0 < r k := by intro k; dsimp [r]; positivity
  have hranti : Antitone r := by
    intro k m hkm
    dsimp [r]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hkm 1
  let v := fun k => (product X U).vec (mk X U (a k))
  have hpair : ∀ m k, k ≤ m → dist (v m) (v k) < 3 * r k := by
    intro m k hkm
    have ht := dist_triangle (v m) x (v k)
    rw [dist_comm x (v k)] at ht
    have hm := hx m
    have hk := hx k
    have ha := hranti hkm
    have hp := hr k
    change dist (v m) x ≤ r m at hm
    change dist (v k) x ≤ r k at hk
    linarith
  let P : Nat → Nat → Prop := fun m n =>
    ∀ k ∈ Finset.range (m + 1), ‖(X n).tr.toPreGNS (a m n - a k n)‖ ≤ 3 * r k
  have hP : ∀ m, ∀ᶠ n in (U : Filter Nat), P m n := by
    intro m
    apply (eventually_all_finset (Finset.range (m + 1))).2
    intro k hk
    have hkm : k ≤ m := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk
    exact ((dist_tendsto X U (a m) (a k)).eventually
      (gt_mem_nhds (hpair m k hkm))).mono (fun _ h => h.le)
  let bseq := bounded X (fun n => a (diagonalDepth P n - 1) n) K (fun n => hA _ n)
  let y := (product X U).vec (mk X U bseq)
  have hy : ∀ k, dist y (v k) ≤ 3 * r k := by
    intro k
    apply le_of_tendsto (dist_tendsto X U bseq (a k))
    filter_upwards [diagonalDepth_pred_eventually P (U : Filter Nat) hU hP k] with n hn
    exact hn.2 k (Finset.mem_range.mpr (by omega))
  have hxy : y = x := by
    apply dist_eq_zero.mp
    apply le_antisymm _ dist_nonneg
    have hz : Tendsto (fun k => 4 * r k) atTop (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds hz
    intro k
    have ht := dist_triangle y (v k) x
    have hb := hy k
    have hk := hx k
    change dist (v k) x ≤ r k at hk
    linarith
  exact ⟨bseq,hxy⟩

theorem lift_selfAdjoint (hU : (U : Filter ℕ) ≤ atTop) (t : (product X U).Alg) (ht : IsSelfAdjoint t) :
    ∃ b : Sections X, mk X U b = t := by
  choose a ha h using fun k : ℕ =>
    exists_bounded_approx X U t ht (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨b,hb⟩ := exists_diagonal X U hU ‖t‖ a (fun k n => (bound X (a k) n).trans (ha k))
    ((product X U).vec t) (fun k => (h k).le)
  exact ⟨b,(product X U).vec_inj (faithful X U) hb⟩

theorem surjective (hU : (U : Filter ℕ) ≤ atTop) : Function.Surjective (mk X U) := by
  intro t
  obtain ⟨a,ha⟩ := lift_selfAdjoint X U hU (realPart t) (realPart t).property
  obtain ⟨b,hb⟩ := lift_selfAdjoint X U hU (imaginaryPart t) (imaginaryPart t).property
  exact ⟨a + Complex.I • b, by rw [map_add,map_smul,ha,hb,realPart_add_I_smul_imaginaryPart]⟩

private theorem map_pos {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (φ : A →⋆ₐ[ℂ] B) (a : A) (ha : IsSelfAdjoint a) : φ a⁺ = (φ a)⁺ := by
  rw [CFC.posPart_def,CFC.posPart_def]
  exact φ.toNonUnitalStarAlgHom.map_cfcₙ (·⁺ : ℝ → ℝ) a (by fun_prop) (by simp) (map_continuous φ) ha (ha.map φ)

theorem lift_projection (hU : (U : Filter ℕ) ≤ atTop) (p : (product X U).Alg) (hp : IsStarProjection p) :
    ∃ q : Sections X, mk X U q = p ∧ ∀ n, IsStarProjection (q n) := by
  obtain ⟨b,hb⟩ := surjective X U hU p
  let a := b + star b - 1
  have ha : IsSelfAdjoint a := by simp [a,IsSelfAdjoint,star_add,add_comm]
  have hea : mk X U a = p - (1 - p) := by
    simp only [a,map_sub,map_add,map_star,map_one,hb,hp.isSelfAdjoint.star_eq]
    abel
  let q := bounded X (fun n => support (X n).M (a n)⁺) 1
    (fun n => (support_isProjection _ _).norm_le)
  have hqa : q * a = a⁺ := by
    apply ext
    intro n
    change eval X n (q * a) = eval X n a⁺
    rw [map_mul,map_pos _ _ ha]
    exact positive_support_mul (X n).M _ (ha.map (eval X n))
  have hpq : mk X U q * (p - (1 - p)) = p := by
    rw [← hea,← map_mul,hqa,map_pos _ _ ha]
    exact (CFC.posPart_negPart_unique hea (by rw [mul_sub,mul_one,hp.isIdempotentElem.eq,sub_self])
      hp.nonneg hp.one_sub.nonneg).1
  refine ⟨q,?_,fun n => support_isProjection _ _⟩
  have hr : p * (p - (1 - p)) = p := by simp [mul_sub,hp.isIdempotentElem.eq]
  have hs : (p - (1 - p)) * (p - (1 - p)) = 1 := by
    rw [sub_mul,hr,sub_mul,one_mul,hr]
    abel
  exact calc
    _ = mk X U q * ((p - (1 - p)) * (p - (1 - p))) := by rw [hs,mul_one]
    _ = p := by rw [← mul_assoc,hpq,hr]

end SynchronousBinary.Tsirelson.Restricted
