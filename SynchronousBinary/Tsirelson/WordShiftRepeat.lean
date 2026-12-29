import SynchronousBinary.Tsirelson.WordShiftBlocks

/-! Repeated transfers need to change the ultrafilter back to the chosen
free ultrafilter. It suffices to retain a finite list of moments, including
the squared residuals of the operator equations. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.MatrixState
open Filter MatrixAnalysis
open Six.Front.DoubleLimit (U flatU flatU_atTop)
open scoped Topology ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000

variable {ω : Ultrafilter ℕ} (C : MatrixState ω)

def sequenceMap := C.quotient.toStarAlgHom.comp
  (matrixQuotientStarAlgHom C.dims (ω : Filter ℕ))

theorem sequenceMap_tendsto (x : BoundedMatrixSequence C.dims) :
    Tendsto (fun n => normalizedTrace (x.val n)) (ω : Filter ℕ)
      (𝓝 (C.τ (C.sequenceMap x))) := by
  change Tendsto _ _ (𝓝 (C.τ (C.quotient (matrixQuotientMk _ _ x))))
  rw [C.preserves,matrixUltratrace_mk]
  exact matrixSequenceUltratrace_tendsto C.dims C.hd ω x

def precompose (d φ : ℕ → ℕ) :
    BoundedMatrixSequence d →⋆ₐ[ℂ] BoundedMatrixSequence (d ∘ φ) where
  toFun x := ⟨fun n => x.val (φ n),by
    obtain ⟨k,hk,h⟩ := x.property
    exact ⟨k,hk,fun n => h _⟩⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_star' _ := rfl
  commutes' _ := rfl

theorem change_filter {J : Type*} [Fintype J] (X : J → BoundedMatrixSequence C.dims) :
    ∃ D : MatrixState U, ∃ F : BoundedMatrixSequence C.dims →⋆ₐ[ℂ] D.A,
      ∀ i, D.τ (F (X i)) = C.τ (C.sequenceMap (X i)) := by
  let f := fun n i => normalizedTrace ((X i).val n)
  let v := fun i => C.τ (C.sequenceMap (X i))
  have h : Tendsto f (ω : Filter ℕ) (𝓝 v) :=
    tendsto_pi_nhds.mpr fun i => C.sequenceMap_tendsto (X i)
  obtain ⟨z,hz,hlim⟩ := mem_closure_iff_seq_limit.mp (mem_closure_of_tendsto h
    (Eventually.of_forall (fun n => Set.mem_range_self (f:=f) n)))
  choose φ hφ using hz
  let D := matrixState (C.dims ∘ φ) (fun i => C.hd (φ i)) U Nat.hyperfilter_le_atTop
  let F := D.sequenceMap.comp (precompose C.dims φ)
  refine ⟨D,F,fun i => ?_⟩
  have ht := (tendsto_pi_nhds.mp hlim i).mono_left Nat.hyperfilter_le_atTop
  have he : Tendsto (fun n => f (φ n) i) (U : Filter ℕ) (𝓝 (v i)) := by
    simpa only [hφ] using ht
  exact tendsto_nhds_unique (D.sequenceMap_tendsto (precompose C.dims φ (X i))) he

variable {I : Type*} [Fintype I]

theorem transfer (P : Matrix I I C.A) (hp : IsStarProjection P)
    {κ : ℝ} (ht : (∑ i, P i i) = κ • (1 : C.A)) :
    ∃ D : MatrixState U, ∃ Q : Matrix I I D.A, IsStarProjection Q ∧
      (∑ i, Q i i) = κ • (1 : D.A) ∧
      (∀ i j, D.real (Q i j) = C.real (P i j)) ∧
      ∀ i j k l, D.real (Q i j * Q k l) = C.real (P i j * P k l) := by
  choose p h using fun i j => matrixQuotientMk_surjective C.dims (ω : Filter ℕ)
    (C.quotient.symm (P i j))
  have hp' (i j) : C.sequenceMap (p i j) = P i j :=
    (congrArg C.quotient (h i j)).trans (C.quotient.apply_symm_apply _)
  let J := (I × I) ⊕ (I × I × I × I)
  let K := Option ((I × I) ⊕ (I × I))
  let Y : J → BoundedMatrixSequence C.dims :=
    Sum.elim (fun a => p a.1 a.2) (fun a => p a.1 a.2.1 * p a.2.2.1 a.2.2.2)
  let Z : K → BoundedMatrixSequence C.dims := fun x => x.elim
    ((∑ i, p i i) - (κ:ℂ) • (1 : BoundedMatrixSequence C.dims))
    (Sum.elim (fun a => (∑ k, p a.1 k * p k a.2) - p a.1 a.2)
      (fun a => star (p a.2 a.1) - p a.1 a.2))
  obtain ⟨D,F,hF⟩ := C.change_filter (Sum.elim Y fun i => star (Z i)*Z i)
  have hY (i : J) : D.τ (F (Y i)) = C.τ (C.sequenceMap (Y i)) := hF (.inl i)
  have hZ (i : K) : F (Z i) = 0 := by
    apply D.faithful
    rw [← map_star,← map_mul, show D.τ (F (star (Z i)*Z i)) =
      C.τ (C.sequenceMap (star (Z i)*Z i)) from hF (.inr i),map_mul]
    have h0 : C.sequenceMap (Z i) = 0 := by
      rcases i with _|⟨⟨i,j⟩|⟨i,j⟩⟩
      · simp only [Z, Option.elim_none,map_sub,map_sum,hp',map_smul,map_one, ht]
        rw [Complex.coe_smul,sub_self]
      · simp only [Z, Option.elim_some,Sum.elim_inl,map_sub,map_sum,map_mul,hp']
        rw [← Matrix.mul_apply,hp.isIdempotentElem.eq,sub_self]
      · simp only [Z, Option.elim_some,Sum.elim_inr,map_sub,map_star,hp']
        rw [← Matrix.star_apply,hp.isSelfAdjoint.star_eq,sub_self]
    rw [h0,mul_zero,map_zero]
  let Q : Matrix I I D.A := fun i j => F (p i j)
  refine ⟨D,Q,⟨?_,?_⟩,?_,?_,?_⟩
  · change Q * Q = Q
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    simpa only [Z,Option.elim_some,Sum.elim_inl,map_sub,map_sum,map_mul,sub_eq_zero] using
      hZ (some (.inl (i,j)))
  · change star Q = Q
    apply Matrix.ext
    intro i j
    rw [Matrix.star_apply]
    simpa only [Z,Option.elim_some,Sum.elim_inr,map_sub,map_star,sub_eq_zero] using
      hZ (some (.inr (i,j)))
  · rw [← Complex.coe_smul]
    simpa only [Z,Option.elim_none,map_sub,map_sum,map_smul,map_one,
      sub_eq_zero] using hZ none
  · intro i j
    change (D.τ (F (p i j))).re = _
    rw [show D.τ (F (p i j)) = C.τ (C.sequenceMap (p i j)) from hY (.inl (i,j)),hp']
    rfl
  · intro i j k l
    change (D.τ (F (p i j) * F (p k l))).re = _
    rw [← map_mul,show D.τ (F (p i j * p k l)) = C.τ (C.sequenceMap (p i j * p k l))
      from hY (.inr (i,j,k,l)),map_mul,hp',hp']
    rfl

end SynchronousBinary.Tsirelson.Word.MatrixState
