import SynchronousBinary.Tsirelson.LocalCycleAmplify
import SynchronousBinary.Tsirelson.SplitAssembly

/-! Localized §5. The normalized half trace stays attached to the
trial path, so the sole comparison needed is a comparison in a two by
two amplification of the prescribed algebra. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.LocalCycle
open Matrix MatrixAnalysis Filter Split UnitaryConjugation MatrixSpectral
open scoped Topology ComplexOrder
open Weighted (MQ utrace)
set_option maxHeartbeats 1800000

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} {s x y : ι → ℝ}

section
variable {A B : Type} [CStarAlgebra A] [CStarAlgebra B]
    [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]

set_option maxHeartbeats 1600000 in
theorem local_trial (h : Frame M s x y)
    (Φ : Half A ≃⋆ₐ[ℂ] B) (τ : A →ₚ[ℂ] ℂ) (hu : τ 1 = 1)
    (ht : ∀ a b, τ (a*b) = τ (b*a)) (hc : LocalC τ.toLinearMap) (X : ι ⊕ ι → A) (hx : ∀ i, IsSelfAdjoint (X i)) :
    ∃ (ρ : B →ₚ[ℂ] ℂ) (Z : ℝ → ι → B), ρ 1 = 1 ∧ (∀ a b, ρ (a*b) = ρ (b*a)) ∧ LocalC ρ.toLinearMap ∧
      (∀ t i, IsSelfAdjoint (Z t i)) ∧
      (∀ t i n, ρ (Z t i ^ n) =
        mixture τ.toLinearMap (s i) t (X (.inl i)) (X (.inr i)) n) ∧
      Tendsto (fun t => score ρ.toLinearMap M (Z t) / t^2) (𝓝[≠] 0)
        (𝓝 (score τ.toLinearMap (S M s x y) X / 4)) := by
  obtain ⟨ρ,hρ,htr,hmap⟩ := half_state Φ τ hu ht
  have hcρ : LocalC ρ.toLinearMap := by
    apply amplify Φ _ hc
    intro Z
    change ρ (Φ Z) = _
    rw [hmap,tr_apply,Fin.sum_univ_two,Fintype.card_fin]
    norm_num [halfTrace]
  let b (i : ι) := mid (X (.inl i)) (X (.inr i))
  let c (i : ι) := dif (X (.inl i)) (X (.inr i))
  let f := -combine (solve M s x y) c
  let K (i : ι) := Φ (generator (s i) (f i))
  let U (i : ι) := Φ (carrier (s i) (x i) (y i))
  let V (i : ι) := Φ (rotated (x i) (y i) (X (.inl i)) (X (.inr i)))
  have hk (i) : star (K i) = -K i := by
    have hf : IsSelfAdjoint (f i) :=
      (combine_sa (solve M s x y) (fun j => dif_sa (hx (.inl j)) (hx (.inr j))) i).neg
    unfold K
    rw [← map_star,generator_skew _ hf,map_neg]
  refine ⟨ρ,fun t i => trial (K i) (U i) (V i) t,hρ,htr,hcρ,?_,?_,?_⟩
  · exact fun t i => trial_sa (hk i) ((carrier_sa _ _ _).map Φ)
      ((rotated_sa (hx _) (hx _) _ _).map Φ) t
  · intro t i n
    change ρ.toLinearMap _ = _
    rw [trial_laws (τ:=ρ.toLinearMap) htr _ _ _ (hk i),← Complex.coe_smul]
    unfold U V
    rw [← map_smul, ← map_add,affine_rotated, ← map_pow]
    exact (hmap _).trans (mixture_moments _ (h.unit i) _ _ n)
  have hkernel : combine M U = 0 := by
    funext i
    have hh := congrArg Φ (congrFun (h.carrier_kernel (A:=A)) i)
    simpa only [U,combine, map_sum,map_smul,Pi.zero_apply,map_zero] using hh
  have hlim := score_limit (τ:=ρ.toLinearMap) h.positive htr (map_continuous ρ) K U V hkernel
  have hvel (i) : V i + (K i*U i - U i*K i) = Φ (velocity x y b c f 0 i) := by
    unfold V K U rotated
    rw [← map_mul,← map_mul,← map_sub,← map_add,generator_velocity (h.scales i)]
    rfl
  simp_rw [hvel] at hlim
  have hscore : score ρ.toLinearMap M (fun i => Φ (velocity x y b c f 0 i)) =
      score (halfTrace τ.toLinearMap) M (velocity x y b c f 0) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← map_mul]
    exact congrArg (fun z : ℂ => M i j * z.re) (hmap _)
  have hX : Sum.elim (b+c) (b-c) = X := by
    funext i
    rcases i with i|i
    · exact mid_add_dif _ _
    · exact mid_sub_dif _ _
  rw [hscore,h.optimal_velocity (τ:=τ.toLinearMap) ht,hX] at hlim
  exact hlim

end

theorem local_transfer (h : Frame M s x y)
    (ha : AtomicAlignment M s x y)
    {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (N : VonNeumannAlgebra K) (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hu : τ 1 = 1) (ht : ∀ a b, τ (a*b)=τ (b*a)) (hc : LocalC τ.toLinearMap)
    (hm : ∀ {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
      (σ : A →ₗ[ℂ] ℂ), (∀ a b, σ (a*b) = σ (b*a)) → LocalC σ → Transfer σ M) :
    Transfer τ.toLinearMap (S M s x y) := by
  apply transfer_from_atoms N τ hu
  intro P
  let X := fun i => (P i).eval
  have hX (i) : IsSelfAdjoint (X i) := by
    unfold X
    rw [← Weighted.Atoms.staircase]
    exact (P i).toStair.X_sa
  let B := CStarMatrix (Fin 2) (Fin 2) N.toStarSubalgebra
  let Φ : Half N.toStarSubalgebra ≃⋆ₐ[ℂ] B := CStarMatrix.ofMatrixStarAlgEquiv
  obtain ⟨ρ,U,hρ,htρ,hcρ,hU,hlaw,hlim⟩ := local_trial h Φ τ hu ht hc X hX
  have hB := hm ρ.toLinearMap htρ hcρ
  let q := score τ.toLinearMap (S M s x y) X
  apply witness_closed (M:=S M s x y) τ hu X q
  intro ε he
  let R := q / 4 + ε / 8
  obtain ⟨L,_,hall⟩ := ha τ hu ht P R
  let C := ∑ i, ∑ j, |S M s x y i j|
  have hdecay : Tendsto (fun t : ℝ => C * (t*(4*L))) (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_mul,mul_zero] using (hh.mul_const (4*L)).const_mul C
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, score ρ.toLinearMap M (U t) / t^2 < R :=
    (hlim.mono_left (nhdsGT_le_nhdsNE 0)).eventually
      (gt_mem_nhds (show q / 4 < R from lt_add_of_pos_right _ (by positivity)))
  obtain ⟨t,hr,htl,hsmall',hp⟩ := (hsmall.and (hall.and
    ((hdecay.eventually (gt_mem_nhds (by positivity : 0 < ε/4))).and self_mem_nhdsWithin))).exists
  obtain ⟨d,hd,Z,hZ,hl,hcost⟩ := hB (U t) (hU t)
  have hz : score (utrace d hd) M Z / t^2 ≤ R :=
    (div_le_div_of_nonneg_right hcost (sq_nonneg t)).trans hr.le
  have heq (i k) : (utrace d hd (Z i ^ k)).re =
      (mixture τ.toLinearMap (s i) t (X (.inl i)) (X (.inr i)) k).re :=
    (hl i k).trans (congrArg Complex.re (hlaw t i k))
  obtain ⟨u,hu',Y,W,r,hY,hlY,hW,hs,ha'⟩ := htl d hd Z hZ heq hz
  refine ⟨u,hu',Y,hY,hlY,?_⟩
  have hw : score (halfTrace (utrace u hu')) M W / t^2 ≤ R := by rw [hs]; exact hz
  have hb := h.aligned_bound (show 0 < t from hp) hY hW ha' hw hsmall'.le
  exact hb.trans (by unfold R; linarith)

theorem pair_transfers {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (N : VonNeumannAlgebra K) (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hu : τ 1 = 1) (ht : ∀ a b, τ (a*b)=τ (b*a)) (hc : LocalC τ.toLinearMap)
    (t : ℝ) (hp : 0 < t) : PairTransfers τ.toLinearMap t := by
  apply Split.Cycle.pair_transfer ht _ hp
  refine local_transfer Split.Cycle.frame
    (Split.Cycle.frame.atomic_alignment Split.Cycle.frame_correction) N τ hu ht hc ?_
  intro A _ _ _ _ σ htr hσ
  have hA : Weighted.Transfers σ (fun _ : Fin 5 => 1) := by
    let F : A →⋆ₐ[ℂ] Matrix (Fin 1) (Fin 1) A :=
      { Matrix.scalar (Fin 1) with
        commutes' := by intro c; rfl
        map_star' := by intro a; simp [Matrix.star_eq_conjTranspose] }
    apply pullback F _ (hσ 1 one_pos)
    intro z
    simp [tr_apply]
    change σ (Matrix.scalar (Fin 1) z 0 0) = σ z
    simp
  exact Split.Cycle.cycle_transfer htr hA

end SynchronousBinary.Tsirelson.LocalCycle
