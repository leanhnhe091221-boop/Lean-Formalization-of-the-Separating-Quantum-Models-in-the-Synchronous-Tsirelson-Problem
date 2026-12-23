import SynchronousBinary.Six.Analysis.SixPenaltyLimit
import SynchronousBinary.Six.Clocks.SixChargeDilation

/-! The support-charge perturbation gives exactly the squared-divided-difference
family. All dummy outcomes were eliminated before this limit, so the compact set
of competing moment vectors now has fixed dimension. -/
noncomputable section
namespace SynchronousBinary.Six
open Filter Set MatrixAnalysis
open scoped Topology ComplexOrder
variable {I : Type*} [Fintype I] [DecidableEq I]

private def coeff (x u y : I → ℝ) (s : ℝ) (i j : I) := if i=j then 0 else
  (2*(x i-x j)*(u i-u j)+(y i-y j)^2+s^2*(u i-u j)^2) / ((x i-x j)^2-s^2*(y i-y j)^2)

omit [Fintype I] in
private lemma coeff_zero (x u y : I → ℝ) (inj : Function.Injective x) (i j : I) :
    coeff x u y 0 i j = 2*((u i-u j)/(x i-x j))+((y i-y j)/(x i-x j))^2 := by
  by_cases e : i=j
  · subst j; simp [coeff]
  · simp only [coeff,if_neg e,zero_pow (by decide : 2≠0),zero_mul,sub_zero,add_zero]
    field_simp [sub_ne_zero.mpr (inj.ne e)]

omit [Fintype I] in
private lemma coeff_limit (x u y : I → ℝ) (inj : Function.Injective x) : ContinuousAt (coeff x u y) 0 := by
  apply continuousAt_pi.mpr; intro i; apply continuousAt_pi.mpr; intro j
  by_cases e : i=j
  · simp only [coeff,if_pos e]; exact continuousAt_const
  · simp only [coeff,if_neg e]; fun_prop (disch := simp [sub_ne_zero.mpr (inj.ne e)])

private def posSites (x y : I → ℝ) (s : ℝ) (i : I) := x i+s*y i
private def negSites (x y : I → ℝ) (s : ℝ) (i : I) := x i-s*y i

private lemma ordered_near (x y : I → ℝ) (inj : Function.Injective x) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), OrderedLists (posSites x y s) (negSites x y s) := by
  apply Filter.eventually_all.mpr; intro i; apply Filter.eventually_all.mpr; intro j
  by_cases e : i=j
  · exact .of_forall fun _ ne => False.elim (ne e)
  · have hn : 0 < (x i-x j)*(x i-x j) := mul_self_pos.mpr (sub_ne_zero.mpr (inj.ne e))
    let F (s : ℝ) := (posSites x y s i-posSites x y s j)*(negSites x y s i-negSites x y s j)
    have hc : Continuous F := by unfold F posSites negSites; fun_prop
    have hp : 0 < F 0 := by simpa [F,posSites,negSites] using hn
    have hev : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < F s := (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hp)
    exact hev.mono fun _ hs _ => hs

omit [Fintype I] in
private lemma kernel_identity (x u y : I → ℝ) (s : ℝ) (ord : OrderedLists (posSites x y s) (negSites x y s))
    (i j : I) : quotientWeight (posSites x y s) (negSites x y s) (fun i => x i+s^2*u i) i j - offUnit i j = s^2 * coeff x u y s i j := by
  by_cases e : i=j
  · subst j; simp [coeff,offUnit,quotientWeight]
  · have den : (posSites x y s i-posSites x y s j)*(negSites x y s i-negSites x y s j) =
        (x i-x j)^2-s^2*(y i-y j)^2 := by unfold posSites negSites; ring
    have hn : (x i-x j)^2-s^2*(y i-y j)^2 ≠ 0 := den ▸ (ord i j e).ne'
    rw [offUnit,if_neg e,quotientWeight,den,coeff,if_neg e]; field_simp; ring

private def firstVariation (t h : I → ℝ) (K : Moments I) (v : EffectData I) : ℝ :=
  (∑ i,∑ j,K i j*v.1 i j) + ∑ i,(2*h i/t i)*v.2.1 i

private theorem relaxed_expansion (x t u y h : I → ℝ) (s : ℝ)
    (ord : OrderedLists (posSites x y s) (negSites x y s)) (v : EffectData I) :
    relaxedScore (quotientWeight (posSites x y s) (negSites x y s) (fun i => x i+s^2*u i))
      (fun i => 2*t i+s^2*(2*h i/t i)) (fun i => t i^2) v =
      1-(∑ i,flagError t v i)+s^2*firstVariation t h (coeff x u y s) v := by
  simp only [relaxedScore,kernel_identity x u y s ord,flagError,firstVariation,mul_add,
    Finset.mul_sum,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,mul_assoc]
  ring

private theorem at_flags (x t u y h : I → ℝ) (inj : Function.Injective x) (ht : ∀ i, 0 < t i)
    (v : EffectData I) (hm : ∀ i,v.2.1 i=t i*v.2.2 i i) (he : ∀ i j,v.1 i j=t i*t j*v.2.2 i j) :
    firstVariation t h (coeff x u y 0) v = 2*score (dividedWeights x t u y h) v.2.2 := by
  unfold firstVariation score dividedWeights
  simp only [coeff_zero x u y inj, he, hm, mul_add, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
  · apply Finset.sum_congr rfl; intro i _; field_simp [(ht i).ne']

private theorem normalized_family {I : Type} [Fintype I] (h : ChargeComparison) (M : FiniteModel)
    (P : I → M.algebra.toStarSubalgebra) (hp : ∀ i, IsStarProjection (P i))
    (x t u y b : I → ℝ) (inj : Function.Injective x) (ht : ∀ i, 0 < t i) (tot : ∑ i,t i ≤ 1) :
    Dominated (fun i j => (M.trace (P i*P j)).re) (dividedWeights x t u y b) := by
  classical
  let τ := realPartTrace M.trace.toLinearMap
  let S : SubEffects I M.algebra.toStarSubalgebra := {
    effect i := t i • P i
    cover := P
    positive i := smul_nonneg (ht i).le (hp i).nonneg
    subunital := calc (∑ i,t i • P i) ≤ ∑ i, t i • (1:M.algebra.toStarSubalgebra) :=
                        Finset.sum_le_sum fun i _ => smul_le_smul_of_nonneg_left (hp i).le_one (ht i).le
                      _ ≤ 1 := by rw [← Finset.sum_smul]; simpa only [one_smul] using smul_le_smul_of_nonneg_right tot (zero_le_one : (0:M.algebra.toStarSubalgebra) ≤ 1)
    projection := hp
    fixes i := by rw [mul_smul_comm,(hp i).isIdempotentElem.eq] }
  let src := effectData τ S.effect S.cover
  have sm (i) : src.2.1 i = t i*src.2.2 i i := by change τ (t i • P i) = t i*τ (P i*P i); rw [map_smul,smul_eq_mul,(hp i).isIdempotentElem.eq]
  have se (i j) : src.1 i j = t i*t j*src.2.2 i j := by
    change τ ((t i • P i)*(t j • P j))=t i*t j*τ (P i*P j)
    simp only [smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul,mul_assoc,mul_left_comm]
  have es (i) : flagError t src i = 0 := by rw [flagError, se, sm]; ring
  obtain ⟨v,hv,zero,best⟩ := compact_penalty_limit (effectHull I) (effectHull_compact _) (fun v => ∑ i,flagError t v i)
    (by unfold flagError; fun_prop) (fun v hv => Finset.sum_nonneg fun i _ => (effectHull_rigidity t hv).1 i)
    (firstVariation t b) (by unfold firstVariation; fun_prop) src (L := 𝓝[>] (0:ℝ))
    (fun s : ℝ => s^2) (coeff x u y) (coeff x u y 0)
    (by simpa using ((continuous_pow 2).continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
    ((coeff_limit x u y inj).tendsto.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with s hs; exact sq_pos_of_pos hs) (by
      filter_upwards [ordered_near x y inj] with s ord
      obtain ⟨v,hv,le⟩ := h.relaxed M S (posSites x y s) (negSites x y s) (fun i => x i+s^2*u i)
        (fun i => 2*t i+s^2*(2*b i/t i)) (fun i => t i^2) ord (fun i => sq_nonneg _)
      change relaxedScore _ _ _ src ≤ relaxedScore _ _ _ v at le
      rw [relaxed_expansion x t u y b s ord,relaxed_expansion x t u y b s ord] at le
      simp only [es,Finset.sum_const_zero,sub_zero] at le
      exact ⟨v,hv,by linarith only [le]⟩)
  obtain ⟨nonneg,hproj,rigid⟩ := effectHull_rigidity t hv
  have individual (i) : flagError t v i = 0 := le_antisymm (zero ▸ Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ i)) (nonneg i)
  have equality := rigid individual
  rw [at_flags _ _ _ _ _ inj ht _ sm se, at_flags _ _ _ _ _ inj ht _ equality.1 equality.2] at best
  exact ⟨_,hproj,by change score _ src.2.2 ≤ _; linarith only [best]⟩

/-- This is the manuscript's implication from the comparison of support-charged
POVMs to its divided-difference projection-family comparison. -/
theorem ChargeComparison.family (h : ChargeComparison) : FamilyComparison := by
  intro I _ M P hP x t u y b hx ht
  let g := (1 + ∑ i,t i)⁻¹
  have hsum : 0 ≤ ∑ i,t i := Finset.sum_nonneg fun i _ => (ht i).le
  have hg : 0 < g := inv_pos.mpr (by linarith)
  have tot : (∑ i,g*t i) ≤ 1 := by rw [← Finset.mul_sum]; dsimp [g]; rw [inv_mul_le_iff₀ (by linarith : 0<1+∑ i,t i)]; linarith
  have H := normalized_family h M P hP x (fun i => g*t i) u y (fun i => g^2*b i) hx (fun i => mul_pos hg (ht i)) tot
  have same : dividedWeights x t u y b = (g^2)⁻¹ • dividedWeights x (fun i => g*t i) u y (fun i => g^2*b i) := by
    apply Prod.ext
    · funext i j; simp only [dividedWeights,Prod.smul_fst,Pi.smul_apply,smul_eq_mul]; field_simp [hg.ne']
    · funext i; simp [dividedWeights, hg.ne']
  rw [same]
  exact H.smul (inv_nonneg.mpr (sq_nonneg _))

theorem not_quotientComparison : ¬ QuotientComparison := fun h => not_familyComparison h.charge.family

end SynchronousBinary.Six
