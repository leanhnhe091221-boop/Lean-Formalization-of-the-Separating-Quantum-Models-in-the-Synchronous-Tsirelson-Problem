import SynchronousBinary.VonNeumannAmplification
import SynchronousBinary.RepresentedAmplifiedTrace
import SynchronousBinary.VonNeumannEquivTraceStructure

/-! Normalized matrix amplifications of a finite von Neumann algebra.
Each diagonal compression preserves directed positive suprema by strong
convergence on the Hilbert direct sum. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000

namespace SynchronousBinary.Tsirelson
open HilbertMatrix VonNeumannProjection MatrixSpectral Filter
open scoped ComplexOrder Topology

namespace AmplifiedTrace

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype I] [DecidableEq I] (N : VonNeumannAlgebra H)

def diag (i : I) (x : (amplification (I := I) N).toStarSubalgebra) : N.toStarSubalgebra :=
  (amplificationEquiv N).symm x i i

theorem positive (i : I) {x : (amplification (I := I) N).toStarSubalgebra}
    (hx : 0 ≤ x) : 0 ≤ diag N i x := by
  have hr : x = star (CFC.sqrt x) * CFC.sqrt x := by
    rw [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self x hx]
  rw [hr,diag,map_mul,map_star,Matrix.star_eq_conjTranspose,Matrix.mul_apply]
  exact Finset.sum_nonneg fun j _ => star_mul_self_nonneg _

theorem mono (i : I) : Monotone (diag N i) := by
  intro x y h
  have hh := positive N i (sub_nonneg.mpr h)
  unfold diag at hh ⊢
  rwa [map_sub,Matrix.sub_apply,sub_nonneg] at hh

variable (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ)

theorem diag_tendsto (hn : NormalOnPositive N τ)
    {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (x : ι → (amplification (I := I) N).toStarSubalgebra)
    (hx : Monotone x) (hp : ∀ j, 0 ≤ x j)
    (X : (amplification (I := I) N).toStarSubalgebra)
    (hl : ∀ v, Tendsto (fun j => (x j).val v) atTop (𝓝 (X.val v))) (i : I) :
    Tendsto (fun j => (τ (diag N i (x j))).re) atTop (𝓝 (τ (diag N i X)).re) := by
  let f (j : ι) := diag N i (x j)
  have hm : Monotone f := (mono N i).comp hx
  have hd : DirectedOn (· ≤ ·) (Set.range f) := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    obtain ⟨c,hac,hbc⟩ := exists_ge_ge a b
    exact ⟨f c,⟨c,rfl⟩,hm hac,hm hbc⟩
  have hf : ∀ y ∈ Set.range f, 0 ≤ y := by
    rintro _ ⟨a,rfl⟩
    exact positive N i (hp a)
  have hlim (v : H) : Tendsto (fun j => (f j).val v) atTop (𝓝 ((diag N i X).val v)) :=
    (coordinate i).continuous.continuousAt.tendsto.comp (hl (injection i v))
  have hub := PositiveOperator.strong_limit_isLUB (fun j => (f j).val)
    (fun _ _ h => hm h) (diag N i X).val hlim
  have hu : IsLUB (Set.range f) (diag N i X) :=
    ⟨fun _ ⟨a,ha⟩ => ha ▸ hub.1 ⟨a,rfl⟩,
      fun y hy => hub.2 (fun _ ⟨a,ha⟩ => ha ▸ hy ⟨a,rfl⟩)⟩
  have ht := hn (Set.range f) (Set.range_nonempty _) hd hf _ hu
  rw [←Set.range_comp] at ht
  exact tendsto_atTop_isLUB (fun _ _ h => (Complex.le_def.mp (τ.monotone (hm h))).1) ht

theorem normal (hn : NormalOnPositive N τ) :
    NormalOnPositive (amplification (I := I) N) (representedTrace (amplificationEquiv N) τ) := by
  intro s hs hd hp X hX
  let : Nonempty s := hs.to_subtype
  let : IsDirectedOrder s := hd.isDirectedOrder
  let f (x : s) := x.val
  have hm : Monotone f := fun _ _ h => h
  have hpos (x : s) : 0 ≤ f x := hp _ x.property
  have hb (x : s) : ‖f x‖ ≤ ‖X‖ :=
    CStarAlgebra.norm_le_norm_of_nonneg_of_le (hpos x) (hX.1 x.property)
  obtain ⟨Y,_,hY,hl⟩ := bounded_positive_strong_supremum (amplification N)
    f hpos hm ‖X‖ (norm_nonneg X) hb
  have hr : Set.range f = s := Subtype.range_coe
  rw [hr] at hY
  rw [hY.unique hX] at hl
  let σ := representedTrace (amplificationEquiv (I := I) N) τ
  have ht : Tendsto (fun x => (σ (f x)).re) atTop (𝓝 (σ X).re) := by
    simp only [σ,representedTrace_apply,Complex.re_sum]
    exact tendsto_finsetSum Finset.univ (fun i _ => diag_tendsto N τ hn f hm hpos X hl i)
  have hu := isLUB_of_tendsto_atTop
    (show Monotone (fun x => (σ (f x)).re) from fun _ _ h =>
      (Complex.le_def.mp (σ.monotone (hm h))).1) ht
  rw [←hr,←Set.range_comp]
  exact hu

theorem faithful (hf : ∀ a, τ (star a*a) = 0 → a = 0)
    (x : (amplification (I := I) N).toStarSubalgebra)
    (hx : representedTrace (amplificationEquiv N) τ (star x*x) = 0) : x = 0 := by
  let Y := (amplificationEquiv N).symm x
  have hpos (i j : I) : 0 ≤ τ (star (Y j i) * Y j i) :=
    τ.map_nonneg (star_mul_self_nonneg _)
  simp only [representedTrace_apply,map_mul,map_star,Matrix.star_eq_conjTranspose,
    Matrix.mul_apply,Matrix.conjTranspose_apply,map_sum] at hx
  apply (amplificationEquiv N).symm.injective
  rw [map_zero]
  apply Matrix.ext
  intro j i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    Finset.sum_nonneg (fun j _ => hpos i j))).mp hx i (Finset.mem_univ i)
  exact hf (Y j i) ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hpos i j)).mp
    hi j (Finset.mem_univ j))

end AmplifiedTrace

/-- Realize any positive matrix amplification as a concrete finite von
Neumann algebra carrying its faithful normal normalized trace. -/
theorem amplification_model {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N : VonNeumannAlgebra H) (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hτ : τ 1=1) (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0)
    (hn : NormalOnPositive N τ) (k : ℕ) (hk : 0 < k) :
    ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : CompleteSpace G)
      (V : VonNeumannAlgebra G) (θ : V.toStarSubalgebra →ₚ[ℂ] ℂ)
      (q : V.toStarSubalgebra ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) N.toStarSubalgebra),
      θ 1=1 ∧ (∀ a b, θ (a*b)=θ (b*a)) ∧ (∀ a, θ (star a*a)=0 → a=0) ∧
      NormalOnPositive V θ ∧ (∀ a : V.toStarSubalgebra, star a*a = 1 → a*star a = 1) ∧
      ∀ Y, (k : ℂ) * θ Y = ∑ i, τ (q Y i i) := by
  let V := amplification (I := Fin k) N
  let Φ := amplificationEquiv (I := Fin k) N
  let ν := representedTrace Φ τ
  have hv := representedTrace_properties Φ τ hτ htr
  have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  let θ : V.toStarSubalgebra →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ ((k:ℂ)⁻¹ • ν.toLinearMap) (by
    intro x hx
    exact mul_nonneg (by positivity) (ν.map_nonneg hx))
  have he (a : V.toStarSubalgebra) : θ a = (k:ℂ)⁻¹ * ν a := rfl
  have hθ (a : V.toStarSubalgebra) : (k : ℂ) * θ a = ν a := by
    rw [he, ←mul_assoc, mul_inv_cancel₀ hkc,one_mul]
  have htc (a b) : θ (a*b) = θ (b*a) :=
    congrArg ((k:ℂ)⁻¹ * ·) (hv.2 a b)
  have htf (a) (ha : θ (star a*a)=0) : a=0 := by
    apply AmplifiedTrace.faithful N τ hf
    change ν _ = 0
    rw [←hθ,ha,mul_zero]
  refine ⟨Space (Fin k) H,inferInstance,inferInstance,inferInstance,V,θ,Φ.symm,
    ?_,htc,htf,?_,?_,hθ⟩
  · rw [he]
    unfold ν
    rw [hv.1,Fintype.card_fin,inv_mul_cancel₀ hkc]
  · apply normal_positive_of_scaled_starEquiv (StarAlgEquiv.refl ℂ V.toStarSubalgebra) ν θ
      (k:ℝ)⁻¹ (by positivity) _ (AmplifiedTrace.normal N τ hn)
    intro a
    rw [Complex.ofReal_inv,Complex.ofReal_natCast]
    exact he a
  · intro a ha
    have hp : IsStarProjection (a*star a) := by
      constructor
      · change (a*star a)*(a*star a)=a*star a
        rw [mul_assoc, ←mul_assoc (star a),ha,one_mul]
      · simp only [IsSelfAdjoint,star_mul,star_star]
    apply Eq.symm
    apply sub_eq_zero.mp
    apply htf
    rw [hp.one_sub.isSelfAdjoint.star_eq,hp.one_sub.isIdempotentElem.eq,
      map_sub,htc a,ha,sub_self]

end SynchronousBinary.Tsirelson

