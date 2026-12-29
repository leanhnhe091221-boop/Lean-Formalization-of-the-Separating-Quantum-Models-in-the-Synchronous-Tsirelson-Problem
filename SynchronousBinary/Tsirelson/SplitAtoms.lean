import SynchronousBinary.Tsirelson.WeightedDiagonal
import SynchronousBinary.Tsirelson.SplitTrial
import SynchronousBinary.Tsirelson.SmallAtoms
import SynchronousBinary.SixSpectralCopy

/-! §5.1. Splitting the two spectral clusters for finite laws. Interpolate the
sign function on the union of the two affine images of the lists of atoms.
Polynomial identities transfer to the matrix quotient by faithfulness of its
trace, including when a list has repeated locations or zero spectral masses. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Split
open Filter MatrixAnalysis Polynomial
open scoped Topology ComplexOrder
open Weighted (MQ utrace Atoms)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {A : Type} [CStarAlgebra A]

private def atomicHom (p : Atoms A) : (Fin (p.n+1) → ℝ) →ₐ[ℝ] A where
  toFun f := ∑ i, f i • p.R i
  map_zero' := by simp
  map_one' := by simp [p.total]
  map_add' f g := by simp [add_smul, Finset.sum_add_distrib]
  map_mul' f g := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i hi]
    · rw [smul_mul_assoc, mul_smul_comm, smul_smul, (p.proj i).isIdempotentElem.eq]
      rfl
    · intro j _ hj
      rw [smul_mul_assoc, mul_smul_comm, p.orth i j (Ne.symm hj), smul_zero, smul_zero]
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
      mul_one, ← Finset.smul_sum, p.total]

private theorem eval_cluster (p : Atoms A) (s t c : ℝ) (P : Polynomial ℝ)
    (he : ∀ i, P.eval (s+t*p.loc i) = c) :
    aeval (s • (1:A) + t • p.eval) P = c • (1:A) := by
  have h : atomicHom p p.loc = p.eval := by
    change (∑ i, p.loc i • p.R i) = _
    simp only [Atoms.eval, Complex.coe_smul]
  have hf : atomicHom p (s • 1 + t • p.loc) = s • (1:A) + t • p.eval := by
    rw [map_add, map_smul, map_one, map_smul, h]
  rw [← hf, Six.aeval_diagonal]
  have e : (fun i => P.eval ((s • 1 + t • p.loc) i)) = c • (1 : Fin (p.n+1) → ℝ) := by
    funext i
    simp [he]
  rw [e, map_smul, map_one]

private theorem sign_poly (b : ℝ) (hb : 0 < b) (p q : Atoms A) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ P : Polynomial ℝ,
      aeval (b • (1:A) + t • p.eval, (-b) • (1:A) + t • q.eval) P = ((1:A),(-1:A)) := by
  classical
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 0 < b + t * p.loc i := by
    refine eventually_all.mpr fun i => ?_
    exact ((ht.mul_const (p.loc i)).const_add b).eventually (lt_mem_nhds (by simpa using hb))
  have hq : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, -b + t * q.loc i < 0 := by
    refine eventually_all.mpr fun i => ?_
    exact ((ht.mul_const (q.loc i)).const_add (-b)).eventually (gt_mem_nhds (by simpa using hb))
  filter_upwards [hp, hq] with t hpos hneg
  let s := Finset.univ.image (fun i => b + t * p.loc i) ∪
    Finset.univ.image (fun i => -b + t * q.loc i)
  let f := fun x : ℝ => if 0 < x then (1:ℝ) else -1
  let P := Lagrange.interpolate s id f
  have hP (x : ℝ) (hx : x ∈ s) : P.eval x = f x :=
    Lagrange.eval_interpolate_at_node f Function.injective_id.injOn hx
  refine ⟨P, Prod.ext ?_ ?_⟩
  · change AlgHom.fst ℝ A A _ = (1:A)
    rw [← aeval_algHom_apply]
    have h := eval_cluster p b t 1 P fun i => by
      rw [hP _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
      exact if_pos (hpos i)
    simpa using h
  · change AlgHom.snd ℝ A A _ = (-1:A)
    rw [← aeval_algHom_apply]
    have h := eval_cluster q (-b) t (-1) P fun i => by
      rw [hP _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
      exact if_neg (hneg i).not_gt
    simpa using h

private def halfReal (τ : A →ₗ[ℂ] ℂ) : A × A →ₗ[ℝ] ℝ :=
  let f := Complex.reLm.comp (τ.restrictScalars ℝ)
  (1/2 : ℝ) • (f.comp (LinearMap.fst ℝ A A) + f.comp (LinearMap.snd ℝ A A))

private theorem halfReal_apply (τ : A →ₗ[ℂ] ℂ) (a : A × A) :
    halfReal τ a = ((τ a.1).re + (τ a.2).re)/2 := by
  change (1/2 : ℝ) * ((τ a.1).re + (τ a.2).re) = _
  ring

private def realTrace (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) : MQ d →ₗ[ℝ] ℝ :=
  Complex.reLm.comp ((utrace d hd).restrictScalars ℝ)

private theorem faithfulTrace (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) :
    Six.FaithfulSquares (realTrace d hd) := by
  intro x hx he
  apply (matrixUltratrace_faithful d hd (hyperfilter ℕ) x).mp
  refine Complex.ext ?_ (matrixUltratrace_gram_im d hd (hyperfilter ℕ) x)
  rw [hx.star_eq, ← sq]
  exact he

/-- The comparison variable has a trace-zero symmetry as its sign, and a
commuting velocity. The two corner laws of the velocity are recovered at every
order, with the normalization of the two corners included. -/
theorem split_atoms_pos [PartialOrder A] [StarOrderedRing A] (s : ℝ) (hs : 0 < s)
    (τ : A →ₚ[ℂ] ℂ) (_hu : τ 1 = 1) (_ht : ∀ a b, τ (a*b) = τ (b*a)) (p q : Atoms A) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) (Z : MQ d),
    IsSelfAdjoint Z →
    (∀ k : ℕ, (utrace d hd (Z^k)).re = (mixture τ.toLinearMap s t p.eval q.eval k).re) →
    ∃ T D : MQ d, IsSelfAdjoint T ∧ T*T=1 ∧ utrace d hd T = 0 ∧ IsSelfAdjoint D ∧
      D*T = T*D ∧ Z = (s:ℂ) • T + (t:ℂ) • D ∧
      ∀ k : ℕ, (utrace d hd ((1+T)*D^k)).re = (τ (p.eval^k)).re ∧
        (utrace d hd ((1-T)*D^k)).re = (τ (q.eval^k)).re := by
  filter_upwards [sign_poly s hs p q, self_mem_nhdsWithin] with t hP ht
  obtain ⟨P, hp⟩ := hP
  have ht0 : t ≠ 0 := (show 0 < t from ht).ne'
  let z : A × A := (s • (1:A) + t • p.eval, (-s) • (1:A) + t • q.eval)
  let Q := Polynomial.C t⁻¹ * (Polynomial.X - Polynomial.C s * P)
  have hq : aeval z Q = (p.eval, q.eval) := by
    have hz : z = s • ((1:A),(-1:A)) + t • (p.eval,q.eval) := by
      simp only [z, Prod.smul_mk, smul_neg, neg_smul]
      rfl
    change aeval z P = _ at hp
    unfold Q
    rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, map_sub, aeval_X, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, hp, hz, add_sub_cancel_left, inv_smul_smul₀ ht0]
  intro d hd Z hZ hl
  have hm : Six.SameMoments (halfReal τ.toLinearMap) (realTrace d hd) z Z := by
    intro n
    rw [halfReal_apply]
    change _ = (utrace d hd (Z^n)).re
    rw [hl n]
    simp only [z, Prod.pow_fst, Prod.pow_snd, mixture, neg_smul,
      Complex.coe_smul, Complex.div_ofNat_re, Complex.add_re]
  let T := aeval Z P
  let D := aeval Z Q
  have hT : IsSelfAdjoint T := Six.selfAdjoint_aeval_real hZ P
  change aeval z P = _ at hp
  refine ⟨T, D, hT, ?_, ?_, Six.selfAdjoint_aeval_real hZ Q, ?_, ?_, ?_⟩
  · have h := hm.transfer_relation hZ (faithfulTrace d hd) (p := P * P) (q := 1) (by
      rw [map_mul, hp, map_one]
      ext <;> simp)
    simpa only [map_mul, map_one] using h
  · refine Complex.ext ?_ ?_
    · change realTrace d hd T = 0
      unfold T
      rw [← hm.polynomial, hp, halfReal_apply]
      simp
    · have hreal : utrace d hd T = star (utrace d hd T) :=
        (congrArg (utrace d hd) hT.star_eq).symm.trans (matrixUltratrace_star d hd _ T)
      have him := congrArg Complex.im hreal
      rw [Complex.star_def, Complex.conj_im] at him
      exact eq_zero_of_neg_eq him.symm
  · unfold D T
    rw [← map_mul, mul_comm Q P, map_mul]
  · unfold T D Q
    rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_sub,
      aeval_X, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Complex.coe_smul, Complex.coe_smul, smul_inv_smul₀ ht0, add_sub_cancel]
  intro k
  constructor
  · have h := hm.polynomial ((1+P)*Q^k)
    rw [map_mul, map_add, map_one, hp, map_pow, hq, halfReal_apply, map_mul, map_add,
      map_one, map_pow] at h
    change realTrace d hd ((1+aeval Z P)*aeval Z Q^k) = _
    rw [← h]
    change ((τ ((1+1)*p.eval^k)).re + (τ ((1+(-1))*q.eval^k)).re)/2 = _
    rw [add_neg_cancel, zero_mul, add_mul, one_mul, map_zero, map_add,
      Complex.zero_re, Complex.add_re]
    ring
  · have h := hm.polynomial ((1-P)*Q^k)
    rw [map_mul, map_sub, map_one, hp, map_pow, hq, halfReal_apply, map_mul, map_sub,
      map_one, map_pow] at h
    change realTrace d hd ((1-aeval Z P)*aeval Z Q^k) = _
    rw [← h]
    change ((τ ((1-1)*p.eval^k)).re + (τ ((1-(-1))*q.eval^k)).re)/2 = _
    rw [sub_self, sub_neg_eq_add, zero_mul, add_mul, one_mul, map_zero, map_add,
      Complex.zero_re, Complex.add_re]
    ring

/-- Unit-scale specialization for the pentagon. -/
theorem split_atoms [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (_hu : τ 1 = 1) (_ht : ∀ a b, τ (a*b) = τ (b*a)) (p q : Atoms A) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (d : ℕ → ℕ) (hd : ∀ k, 0 < d k) (Z : MQ d),
    IsSelfAdjoint Z →
    (∀ k : ℕ, (utrace d hd (Z^k)).re = (mixture τ.toLinearMap 1 t p.eval q.eval k).re) →
    ∃ T D : MQ d, IsSelfAdjoint T ∧ T*T=1 ∧ utrace d hd T = 0 ∧ IsSelfAdjoint D ∧
      D*T = T*D ∧ Z = T + (t:ℂ) • D ∧
      ∀ k : ℕ, (utrace d hd ((1+T)*D^k)).re = (τ (p.eval^k)).re ∧
        (utrace d hd ((1-T)*D^k)).re = (τ (q.eval^k)).re := by
  simpa only [Complex.ofReal_one, one_smul] using split_atoms_pos 1 one_pos τ _hu _ht p q

end SynchronousBinary.Tsirelson.Split
