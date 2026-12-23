import SynchronousBinary.Four.Exact.Determinant

/-!
# Rational coordinates in the remark after Proposition 4.3

A frame is a tuple of maps from the four original subspaces into the
ambient space. At the inclusion frame every nonzero intertwiner is
invertible. This persists near that frame by compactness of the sphere
of normalized intertwiners. The Euler formula guarantees existence.
Perturbing the columns to Gaussian rational vectors then gives an
isomorphic system with bases over ℚ(i).
-/
noncomputable section
namespace SynchronousBinary.FourExact
open Module LinearMap Set

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V]

abbrev Frames (U : System V) := (i : Fin 4) → (U i →L[ℂ] V)

def regularFrames (U : System V) : Set (Frames U) :=
  {L | (∀ i, Function.Injective (L i)) ∧ ∀ A : V →L[ℂ] V, ‖A‖ = 1 →
    (∀ i x, A (L i x) ∈ U i) → Function.Injective A}

lemma regularFrames_open (U : System V) : IsOpen (regularFrames U) := by
  let S := Metric.sphere (0 : V →L[ℂ] V) 1
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let B : Set (Frames U × S) :=
    {p | (∀ i x, p.2.val (p.1 i x) ∈ U i) ∧ ¬Function.Injective p.2.val}
  have hB : IsClosed B := by
    apply IsClosed.inter
    · change IsClosed {p : Frames U × S | ∀ i x, p.2.val (p.1 i x) ∈ U i}
      simp only [Set.ofPred_forall]
      apply isClosed_iInter
      intro i
      apply isClosed_iInter
      intro x
      have hc : Continuous (fun p : Frames U × S => p.2.val (p.1 i x)) :=
        (continuous_subtype_val.comp continuous_snd).clm_apply
          (((continuous_apply i).comp continuous_fst).clm_apply continuous_const)
      exact (U i).closed_of_finiteDimensional.preimage hc
    · exact ContinuousLinearMap.isOpen_injective.isClosed_compl.preimage
        (continuous_subtype_val.comp continuous_snd)
  have he : regularFrames U = {L : Frames U | ∀ i, Function.Injective (L i)} ∩
      (Prod.fst '' B)ᶜ := by
    ext L
    apply and_congr_right
    intro _
    constructor
    · rintro h ⟨⟨M,⟨A,ha⟩⟩,⟨hm,hn⟩,rfl⟩
      exact hn (h A (by simpa [S,Metric.mem_sphere] using ha) hm)
    · intro h A ha hm
      by_contra hn
      exact h ⟨(L,⟨A,by simpa [S,Metric.mem_sphere] using ha⟩),⟨hm,hn⟩,rfl⟩
  rw [he]
  refine IsOpen.inter ?_ (isClosedMap_fst_of_compactSpace B hB).isOpen_compl
  simp only [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  have hc : Continuous (fun L : Frames U => L i) := continuous_apply i
  exact ContinuousLinearMap.isOpen_injective.preimage hc

lemma Stable.inclusion_regular {U : System V} (hu : Stable U) :
    (fun i => (U i).subtypeL) ∈ regularFrames U := by
  refine ⟨fun i => (U i).subtype_injective, ?_⟩
  intro A ha hm
  have hn : A.toLinearMap ≠ 0 := by
    intro h
    have he : A = 0 := ContinuousLinearMap.coe_injective h
    simp [he] at ha
  have hpres : Preserves U U A.toLinearMap :=
    preserves_iff.mpr fun i x hx => hm i ⟨x,hx⟩
  exact (hu.iso_of_nonzero hu rfl rfl hpres hn).1.1

/-- Every frame in the open neighborhood gives a linearly isomorphic
system. The intertwiner maps the new ranges to the original subspaces. -/
theorem Stable.iso_of_regular {U : System V} (hu : Stable U) (hs : slope U < 2)
    {L : Frames U} (hL : L ∈ regularFrames U) :
    ∃ e : V ≃ₗ[ℂ] V, ∀ i, (U i).map e.toLinearMap = LinearMap.range (L i).toLinearMap := by
  let Z : System V := fun i => LinearMap.range (L i).toLinearMap
  have hd (i) : dimC (Z i) = dimC (U i) :=
    congrArg Nat.cast (LinearMap.finrank_range_of_inj (f := (L i).toLinearMap) (hL.1 i))
  have he : 0 < euler Z U := by
    have heq : euler Z U = euler U U := by simp_rw [euler_formula, hd]
    rw [heq,hu.euler_self_eq hs]
    exact one_pos
  obtain ⟨f,hf,hn⟩ := exists_map_of_euler_pos he
  let A := LinearMap.toContinuousLinearMap f
  have hA : A ≠ 0 := (map_ne_zero_iff _ LinearMap.toContinuousLinearMap.injective).mpr hn
  have hi := hL.2 _ (norm_smul_inv_norm (𝕜 := ℂ) hA)
    (fun i x => (U i).smul_mem _ (hf.apply i (show L i x ∈ Z i from ⟨x,rfl⟩)))
  have hinj : Function.Injective f := fun x y h =>
    hi (congrArg (fun z => (‖A‖ : ℂ)⁻¹ • z) h)
  let e := LinearEquiv.ofBijective f ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩
  refine ⟨e.symm, fun i => (Submodule.map_symm_eq_iff e).mpr ?_⟩
  exact eq_of_dimC (hf i) ((dimC_map_inj hinj (Z i)).trans (hd i))

/-- A Gaussian rational, written as a pair of rational coordinates. -/
def gaussianRat (z : ℚ × ℚ) : ℂ := (z.1 : ℂ) + (z.2 : ℂ) * Complex.I

lemma gaussianRat_dense : DenseRange gaussianRat := by
  let f : ℝ × ℝ → ℂ := fun z => (z.1 : ℂ) + z.2 * Complex.I
  have hf : Function.Surjective f := fun z => ⟨(z.re,z.im), Complex.re_add_im z⟩
  have hq : DenseRange (Rat.cast : ℚ → ℝ) := Rat.denseRange_cast
  have he : gaussianRat = f ∘ Prod.map (Rat.cast : ℚ → ℝ) (Rat.cast : ℚ → ℝ) := by
    funext z
    simp [gaussianRat, f]
  rw [he]
  exact hf.denseRange.comp (hq.prodMap hq) (by unfold f; fun_prop)

variable {d : ℕ}

private def gaussianFrame (Y : Submodule ℂ (Fin d → ℂ)) :
    (Fin (finrank ℂ Y) → Fin d → ℚ × ℚ) → (Y →L[ℂ] (Fin d → ℂ)) :=
  fun r => LinearMap.toContinuousLinearMap ((Module.finBasis ℂ Y).constr ℂ
    (fun k j => gaussianRat (r k j)))

private lemma gaussianFrame_dense (Y : Submodule ℂ (Fin d → ℂ)) : DenseRange (gaussianFrame Y) := by
  let e : (Fin (finrank ℂ Y) → Fin d → ℂ) ≃ₗ[ℂ] (Y →L[ℂ] (Fin d → ℂ)) :=
    ((Module.finBasis ℂ Y).constr ℂ).trans LinearMap.toContinuousLinearMap
  have h₁ : DenseRange (fun r : Fin d → ℚ × ℚ => fun j => gaussianRat (r j)) :=
    DenseRange.piMap (fun _ => gaussianRat_dense)
  have h₂ : DenseRange (fun r : Fin (finrank ℂ Y) → Fin d → ℚ × ℚ =>
      fun k j => gaussianRat (r k j)) := DenseRange.piMap (fun _ => h₁)
  have hc := LinearMap.continuous_of_finiteDimensional (𝕜 := ℂ)
    (E := Fin (finrank ℂ Y) → Fin d → ℂ) (F' := Y →L[ℂ] (Fin d → ℂ)) e.toLinearMap
  exact e.surjective.denseRange.comp h₂ hc

/-- The rational-coordinate assertion of the remark following Proposition 4.3.
One change of coordinates works for all four subspaces. -/
theorem Stable.gaussian_rational_bases {U : System (Fin d → ℂ)}
    (hu : Stable U) (hs : slope U < 2) :
    ∃ e : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ), ∀ i,
      ∃ b : Basis (Fin (finrank ℂ (U i))) ℂ ((U i).map e.toLinearMap),
        ∀ k j, ∃ a c : ℚ, (b k).val j = (a : ℂ) + (c : ℂ) * Complex.I := by
  have h := DenseRange.piMap (fun i => gaussianFrame_dense (U i))
  obtain ⟨r,hr⟩ := h.exists_mem_open (regularFrames_open U) ⟨_,hu.inclusion_regular⟩
  let L : Frames U := fun i => gaussianFrame (U i) (r i)
  have hL : L ∈ regularFrames U := hr
  obtain ⟨e,he⟩ := hu.iso_of_regular hs hL
  refine ⟨e,fun i => ?_⟩
  rw [he i]
  let g := LinearEquiv.ofInjective (L i).toLinearMap (hL.1 i)
  refine ⟨(Module.finBasis ℂ (U i)).map g,fun k j => ?_⟩
  refine ⟨(r i k j).1,(r i k j).2,?_⟩
  rw [Basis.map_apply, LinearEquiv.ofInjective_apply]
  change ((Module.finBasis ℂ (U i)).constr ℂ (fun k j => gaussianRat (r i k j))
    (Module.finBasis ℂ (U i) k)) j = _
  rw [Basis.constr_basis]
  rfl

end SynchronousBinary.FourExact
